import Langlands.Shimura.PEL.PrimeWeilFrameBaseChange
import Langlands.AlgebraicGeometry.LocallyNoetherianComponentSchemes

/-! # The clopen locus of integral prime-adic Weil frames -/

universe v w

open CategoryTheory AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

noncomputable section

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)
open Langlands.AlgebraicGeometry (componentOpen componentScheme componentι mem_componentOpen)

section Locus

/-- The point of the base under a geometric point: the image of the closed point. -/
abbrev geometricPointImage {Y : Scheme.{0}} (a : HarrisGeometricPoint Y) : Y :=
  a.hom (IsLocalRing.closedPoint a.Ω)

theorem geometricPointImage_comp {Y Y' : Scheme.{0}} (a : HarrisGeometricPoint Y')
    (f : Y' ⟶ Y) : geometricPointImage (a.comp f) = f (geometricPointImage a) := rfl

theorem geometricPointImage_ofResidue {Y : Scheme.{0}} (x : Y) :
    geometricPointImage (HarrisGeometricPoint.ofResidue Y x) = x :=
  Y.fromSpecResidueField_apply x _

variable {S : Scheme.{0}} [IsLocallyNoetherian S]

/-- A geometric point whose image lies in a connected component factors through the open
component subscheme. -/
theorem exists_geometricPoint_component (a : HarrisGeometricPoint S)
    {c : _root_.ConnectedComponents S}
    (ha : _root_.ConnectedComponents.mk (geometricPointImage a) = c) :
    ∃ a₀ : HarrisGeometricPoint (componentScheme S c), a₀.comp (componentι S c) = a := by
  let : Subsingleton (Spec (CommRingCat.of a.Ω)) := inferInstance
  have hrange : Set.range a.hom ⊆ Set.range (componentι S c) := by
    rintro _ ⟨x, rfl⟩
    rw [Scheme.Opens.range_ι]
    change _root_.ConnectedComponents.mk (a.hom x) = c
    rwa [Subsingleton.elim x (IsLocalRing.closedPoint a.Ω)]
  let lift := IsOpenImmersion.lift (componentι S c) a.hom hrange
  have hlift : lift ≫ componentι S c = a.hom := IsOpenImmersion.lift_fac ..
  refine ⟨{ a with hom := lift }, ?_⟩
  change { a with hom := lift ≫ componentι S c } = a
  rw [hlift]

private theorem componentCondition_isOpen (condition : _root_.ConnectedComponents S → Prop) :
    IsOpen {x : S | condition (_root_.ConnectedComponents.mk x)} := by
  rw [isOpen_iff_mem_nhds]
  intro x hx
  let U := componentOpen S (_root_.ConnectedComponents.mk x)
  have hxU : x ∈ U := rfl
  refine Filter.mem_of_superset (U.isOpen.mem_nhds hxU) ?_
  intro y hy
  change condition (_root_.ConnectedComponents.mk y)
  rw [(mem_componentOpen _ _).mp hy]
  exact hx

/-- The union of the connected components of `S` that contain the image of a geometric
point satisfying `cond`. It is open and closed because the connected components of a locally
Noetherian scheme are open. -/
def geometricConditionLocus (cond : HarrisGeometricPoint S → Prop) : Clopens S where
  carrier := {x | ∃ a, cond a ∧ _root_.ConnectedComponents.mk (geometricPointImage a) =
    _root_.ConnectedComponents.mk x}
  isClopen' := ⟨isOpen_compl_iff.mp (componentCondition_isOpen
      (fun c => ¬ ∃ a, cond a ∧ _root_.ConnectedComponents.mk (geometricPointImage a) = c)),
    componentCondition_isOpen
      (fun c => ∃ a, cond a ∧ _root_.ConnectedComponents.mk (geometricPointImage a) = c)⟩

/-- If `cond` passes from any geometric point to any other within each connected component,
the image of a geometric point lies in the locus exactly when the point satisfies `cond`. -/
theorem mem_geometricConditionLocus_iff (cond : HarrisGeometricPoint S → Prop)
    (hcond : ∀ (c : _root_.ConnectedComponents S)
      (a a' : HarrisGeometricPoint (componentScheme S c)),
      cond (a.comp (componentι S c)) → cond (a'.comp (componentι S c)))
    (a : HarrisGeometricPoint S) :
    geometricPointImage a ∈ geometricConditionLocus cond ↔ cond a := by
  constructor
  · rintro ⟨a₁, h₁, hc⟩
    obtain ⟨a₁', ha₁'⟩ := exists_geometricPoint_component a₁ hc
    obtain ⟨a', ha'⟩ := exists_geometricPoint_component a rfl
    rw [← ha']
    exact hcond _ a₁' a' (by rw [ha₁']; exact h₁)
  · intro h
    exact ⟨a, h, rfl⟩

/-- Under the same hypothesis, a morphism lands in the locus exactly when `cond` holds at the
composite of every geometric point of its source. -/
theorem range_subset_geometricConditionLocus_iff (cond : HarrisGeometricPoint S → Prop)
    (hcond : ∀ (c : _root_.ConnectedComponents S)
      (a a' : HarrisGeometricPoint (componentScheme S c)),
      cond (a.comp (componentι S c)) → cond (a'.comp (componentι S c)))
    {T : Scheme.{0}} (f : T ⟶ S) :
    Set.range f ⊆ geometricConditionLocus cond ↔
      ∀ a : HarrisGeometricPoint T, cond (a.comp f) := by
  constructor
  · intro hr a
    exact (mem_geometricConditionLocus_iff cond hcond (a.comp f)).mp
      (hr ⟨geometricPointImage a, rfl⟩)
  · rintro ha _ ⟨x, rfl⟩
    rw [← geometricPointImage_ofResidue x]
    exact (mem_geometricConditionLocus_iff cond hcond
      ((HarrisGeometricPoint.ofResidue T x).comp f)).mpr (ha _)

end Locus

section Frame

variable {S : Scheme.{0}} [IsLocallyNoetherian S]
  (P : Prerequisites.{0}) {A : AbelianScheme S} (W : DualWitness A)
  (compatibility : RelativeFiniteWeilTransitionStatement.{0})
  (p : ℕ) [Fact p.Prime] (lam : A ⟶ W.dual P)
  (B : Type v) [Ring B] [Algebra ℚ B] (i : B →ₐ[ℚ] Rationalization.End A)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  (ψ : LinearMap.BilinForm ℚ V)

omit [IsLocallyNoetherian S] [Fact p.Prime] in
private theorem isUnit_pow_comp {T : Scheme.{0}} (f : T ⟶ S)
    (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤))) (n : ℕ) :
    IsUnit ((p ^ n : ℕ) : Γ(T, ⊤)) := by
  have h := (hu n).map f.appTop.hom
  rwa [map_natCast] at h

/-- On each connected component, an integral frame at one geometric point gives one at
every geometric point. -/
theorem hasIntegralPrimeFrame_component_constant
    (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤))) (Lat : Submodule ℤ V)
    (c : _root_.ConnectedComponents S) (a a' : HarrisGeometricPoint (componentScheme S c))
    (h : HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle W.evaluation
      compatibility p (Rationalization.ofHom lam) B i V ψ Lat (a.comp (componentι S c))) :
    HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
      P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle W.evaluation
      compatibility p (Rationalization.ofHom lam) B i V ψ Lat (a'.comp (componentι S c)) := by
  let W' := W.pullback P (componentι S c)
  refine (hasIntegralPrimeFrame_baseChange_iff P W (componentι S c) W' compatibility p lam B i
    V ψ Lat a').mp ?_
  exact hasIntegralPrimeFrame_of_connected P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W'.hasDual W'.geometry
    W'.inverseBundle W'.evaluation compatibility p
    (Rationalization.ofHom (W.pullbackMap P (componentι S c) W' lam)) B
    ((rationalBaseChangeEnd (componentι S c) A).comp i) V ψ
    (isUnit_pow_comp p (componentι S c) hu) Lat
    ((hasIntegralPrimeFrame_baseChange_iff P W (componentι S c) W' compatibility p lam B i V ψ
      Lat a).mpr h) a'

/-- On each connected component, an integral frame reducing to given torsion sections at one
geometric point gives one at every geometric point. -/
theorem hasIntegralPrimeFrameReducingTo_component_constant
    (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤))) (Lat : Submodule ℤ V) (N : ℕ) {g : ℕ}
    (b : Fin (2 * g) → V) (wl : SectionTuple A g (p ^ N))
    (c : _root_.ConnectedComponents S) (a a' : HarrisGeometricPoint (componentScheme S c))
    (h : HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
      W.inverseBundle W.evaluation compatibility p (Rationalization.ofHom lam) B i V ψ Lat
      N b wl (a.comp (componentι S c))) :
    HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
      P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
      W.inverseBundle W.evaluation compatibility p (Rationalization.ofHom lam) B i V ψ Lat
      N b wl (a'.comp (componentι S c)) := by
  let W' := W.pullback P (componentι S c)
  refine (hasIntegralPrimeFrameReducingTo_baseChange_iff P W (componentι S c) W' compatibility
    p lam B i V ψ Lat N b wl a').mp ?_
  exact hasIntegralPrimeFrameReducingTo_of_connected P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability W'.hasDual
    W'.geometry W'.inverseBundle W'.evaluation compatibility p
    (Rationalization.ofHom (W.pullbackMap P (componentι S c) W' lam)) B
    ((rationalBaseChangeEnd (componentι S c) A).comp i) V ψ
    (isUnit_pow_comp p (componentι S c) hu) Lat N b (pullbackTuple (componentι S c) wl)
    ((hasIntegralPrimeFrameReducingTo_baseChange_iff P W (componentι S c) W' compatibility p
      lam B i V ψ Lat N b wl a).mpr h) a'

/-- The open and closed locus of `S` where an integral prime-adic Weil frame exists. -/
def primeFrameLiftLocus (Lat : Submodule ℤ V) : Clopens S :=
  geometricConditionLocus (HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle
    W.evaluation compatibility p (Rationalization.ofHom lam) B i V ψ Lat)

/-- The open and closed locus of `S` where an integral prime-adic Weil frame reducing to the
given torsion sections exists. -/
def primeFrameReducingLiftLocus (Lat : Submodule ℤ V) (N : ℕ) {g : ℕ}
    (b : Fin (2 * g) → V) (wl : SectionTuple A g (p ^ N)) : Clopens S :=
  geometricConditionLocus (HasIntegralPrimeFrameReducingTo P.preservation P.composition
    P.unitCoherence P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
    W.inverseBundle W.evaluation compatibility p (Rationalization.ofHom lam) B i V ψ Lat N b wl)

/-- A geometric point lies over the locus exactly when it carries an integral frame. -/
theorem mem_primeFrameLiftLocus_iff (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
    (Lat : Submodule ℤ V) (a : HarrisGeometricPoint S) :
    geometricPointImage a ∈ primeFrameLiftLocus P W compatibility p lam B i V ψ Lat ↔
      HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
        P.comparison P.symmetry P.stability W.hasDual W.geometry W.inverseBundle W.evaluation
        compatibility p (Rationalization.ofHom lam) B i V ψ Lat a :=
  mem_geometricConditionLocus_iff _
    (hasIntegralPrimeFrame_component_constant P W compatibility p lam B i V ψ hu Lat) a

/-- A geometric point lies over the locus exactly when it carries an integral frame reducing
to the given torsion sections. -/
theorem mem_primeFrameReducingLiftLocus_iff (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
    (Lat : Submodule ℤ V) (N : ℕ) {g : ℕ} (b : Fin (2 * g) → V)
    (wl : SectionTuple A g (p ^ N)) (a : HarrisGeometricPoint S) :
    geometricPointImage a ∈
        primeFrameReducingLiftLocus P W compatibility p lam B i V ψ Lat N b wl ↔
      HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
        P.associativity P.comparison P.symmetry P.stability W.hasDual W.geometry
        W.inverseBundle W.evaluation compatibility p (Rationalization.ofHom lam) B i V ψ Lat
        N b wl a :=
  mem_geometricConditionLocus_iff _
    (hasIntegralPrimeFrameReducingTo_component_constant P W compatibility p lam B i V ψ hu Lat
      N b wl) a

/-- A morphism `f : T ⟶ S` lands in the locus exactly when the pulled-back abelian scheme,
with the pulled-back polarization and action, carries an integral frame at every geometric
point of `T`. -/
theorem range_subset_primeFrameLiftLocus_iff (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤)))
    (Lat : Submodule ℤ V) {T : Scheme.{0}} [QuasiSeparatedSpace T] (f : T ⟶ S)
    (W' : DualWitness ((baseChange f).obj A)) :
    Set.range f ⊆ primeFrameLiftLocus P W compatibility p lam B i V ψ Lat ↔
      ∀ a : HarrisGeometricPoint T,
        HasIntegralPrimeFrame P.preservation P.composition P.unitCoherence P.associativity
          P.comparison P.symmetry P.stability W'.hasDual W'.geometry W'.inverseBundle
          W'.evaluation compatibility p (Rationalization.ofHom (W.pullbackMap P f W' lam)) B
          ((rationalBaseChangeEnd f A).comp i) V ψ Lat a := by
  rw [primeFrameLiftLocus, range_subset_geometricConditionLocus_iff _
    (hasIntegralPrimeFrame_component_constant P W compatibility p lam B i V ψ hu Lat) f]
  exact forall_congr' fun a =>
    (hasIntegralPrimeFrame_baseChange_iff P W f W' compatibility p lam B i V ψ Lat a).symm

/-- A morphism `f : T ⟶ S` lands in the locus exactly when the pulled-back abelian scheme
carries, at every geometric point of `T`, an integral frame reducing to the pulled-back
torsion sections. -/
theorem range_subset_primeFrameReducingLiftLocus_iff
    (hu : ∀ n : ℕ, IsUnit ((p ^ n : ℕ) : Γ(S, ⊤))) (Lat : Submodule ℤ V) (N : ℕ) {g : ℕ}
    (b : Fin (2 * g) → V) (wl : SectionTuple A g (p ^ N)) {T : Scheme.{0}}
    [QuasiSeparatedSpace T] (f : T ⟶ S) (W' : DualWitness ((baseChange f).obj A)) :
    Set.range f ⊆ primeFrameReducingLiftLocus P W compatibility p lam B i V ψ Lat N b wl ↔
      ∀ a : HarrisGeometricPoint T,
        HasIntegralPrimeFrameReducingTo P.preservation P.composition P.unitCoherence
          P.associativity P.comparison P.symmetry P.stability W'.hasDual W'.geometry
          W'.inverseBundle W'.evaluation compatibility p
          (Rationalization.ofHom (W.pullbackMap P f W' lam)) B
          ((rationalBaseChangeEnd f A).comp i) V ψ Lat N b (pullbackTuple f wl) a := by
  rw [primeFrameReducingLiftLocus, range_subset_geometricConditionLocus_iff _
    (hasIntegralPrimeFrameReducingTo_component_constant P W compatibility p lam B i V ψ hu Lat
      N b wl) f]
  exact forall_congr' fun a =>
    (hasIntegralPrimeFrameReducingTo_baseChange_iff P W f W' compatibility p lam B i V ψ Lat N
      b wl a).symm

end Frame

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
