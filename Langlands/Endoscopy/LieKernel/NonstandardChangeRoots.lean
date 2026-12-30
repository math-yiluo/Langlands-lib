import Langlands.Endoscopy.LieKernel.NonstandardChangeWeights
import Langlands.Endoscopy.LieKernel.WeilRootChange
import Langlands.Endoscopy.LieKernel.DiscriminantRatioProof
import Langlands.Endoscopy.Nonstandard.IdentifiedCentralizersProof
import Langlands.GroupScheme.Lie.SubgroupLieBaseChange
import Langlands.GroupScheme.Lie.RegularTorusDescent
import Langlands.GroupScheme.Lie.AbelianLieReductiveTorus
import Langlands.GroupScheme.Lie.KernelBaseChangeSpan
import Langlands.GroupScheme.Rational.LeviSplitComponentFactorization

/-! # Roots of a regular chart and roots of the pinned torus -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.LieKernel.NonstandardChangeRoots

open Langlands.GroupScheme Langlands.Endoscopy.Weighted Langlands.Endoscopy.Nonstandard
open Langlands.Endoscopy.TransferFactor Langlands.Endoscopy.LocalDuality
open NonstandardChangeWeights

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 100000

section Split

variable {k : Type} [Field k] {S : CommGroupScheme (Spec (CommRingCat.of k))}

open StableToralClassProof in
/-- Every integral functional on the characters of a split torus is the coordinate
vector of a tangent vector. -/
theorem exists_tangent_coord (hS : IsSplitTorus S.toGrp) (U : characterLattice S →ₗ[ℤ] k) :
    ∃ t : lieKernel S.toGrp k, ∀ χ, coord t χ = U χ := by
  obtain ⟨e, he, _⟩ := Langlands.Ngo.toralTangent k S hS
  refine ⟨(e k).symm (SymmetricAlgebra.lift (U.liftBaseChange k)), fun χ => ?_⟩
  rw [coord, ← he k, Equiv.apply_symm_apply, Langlands.Ngo.toralLinear, SymmetricAlgebra.lift_ι_apply]
  exact (LinearMap.liftBaseChange_tmul (A := k) (l := U) (1 : k) χ).trans (one_smul k (U χ))

/-- A nonzero character of a split torus is detected by an integral functional with values
in a field of characteristic zero. -/
theorem exists_functional_ne [CharZero k] (hS : IsSplitTorus S.toGrp)
    {α : characterLattice S} (hα : α ≠ 0) :
    ∃ U : characterLattice S →ₗ[ℤ] k, U α ≠ 0 := by
  obtain ⟨hfree, hfin⟩ := TorusSurjectionIsogenySection.characterLattice_free_finite hS
  let B := Module.Free.chooseBasis ℤ (characterLattice S)
  obtain ⟨j, hj⟩ : ∃ j, B.repr α j ≠ 0 := by
    by_contra h
    push Not at h
    apply hα
    rw [← B.repr.injective.eq_iff, LinearEquiv.map_zero]
    exact Finsupp.ext h
  refine ⟨(Int.castAddHom k).toIntLinearMap.comp (B.coord j), ?_⟩
  simpa using hj

end Split

variable {F K : Type} [Field F] [Field K] [Algebra F K]

local notation "b" => algebraBaseMap F K

section Chart

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "G_K" => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G

local instance baseChangeAffine : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

local instance baseChangeFiniteType : LocallyOfFiniteType (G_K).X.hom := by
  change LocallyOfFiniteType (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

variable (K) in
/-- The value at a rational torus tangent of the differential of a geometric character. -/
def chartValue (v : lieKernel T.toGrp F) (α : splitCharacters F K T) : K :=
  (Lie.characterValue α (Lie.kernelFieldExtension (K := K) T.toGrp v).val : DualNumber K).snd

/-- The pullback comparison sends the field extension of a rational tangent to its
coefficient extension. -/
theorem kbcle_kernelFieldExtension (y : lieKernel G F) :
    Lie.kernelBaseChangeLinearEquiv F K G K
        (Additive.ofMul (Lie.kernelFieldExtension (K := K) G y)) =
      lieKernelMapLinear G (Algebra.ofId F K) (Additive.ofMul y) := by
  change Additive.ofMul (Lie.kernelBaseChangeEquiv F K G K
    ((Lie.kernelBaseChangeEquiv F K G K).symm _)) = _
  rw [MulEquiv.apply_symm_apply]
  rfl

set_option maxRecDepth 4096 in
/-- The image in `Lie(G)(K)` of a weight vector of `T_K` is an eigenvector of the
extended rational torus tangents, with eigenvalue the chart value. -/
theorem chart_bracket (i : T.toGrp ⟶ G) (v : lieKernel T.toGrp F)
    {α : splitCharacters F K T} {u : Additive (lieKernel G_K K)}
    (hu : u ∈ weightSpace (T := (CommGroupScheme.baseChange b).obj T)
      ((GroupScheme.baseChange b).map i) α) :
    ⁅lieKernelMapLinear G (Algebra.ofId F K) (Additive.ofMul (Lie.targetMap i F v)),
        Lie.kernelBaseChangeLinearEquiv F K G K u⁆ =
      chartValue K v α • Lie.kernelBaseChangeLinearEquiv F K G K u := by
  have h1 := bracket_of_mem_weightSpace (T := (CommGroupScheme.baseChange b).obj T)
    ((GroupScheme.baseChange b).map i)
    (Lie.kernelFieldExtension (K := K) T.toGrp v) hu
  have ht := Lie.kernelFieldExtension_target (K := K) i v
  have h1' : ⁅Additive.ofMul (Lie.kernelFieldExtension (K := K) G (Lie.targetMap i F v)), u⁆ =
      chartValue K v α • u := by
    convert h1 using 3
    rfl
  have h2 := congrArg (Lie.kernelBaseChangeLinearEquiv F K G K) h1'
  rw [Lie.kernelBaseChangeLinearEquiv_lie, LinearEquiv.map_smul, kbcle_kernelFieldExtension] at h2
  exact h2

set_option maxRecDepth 4096 in
/-- A nonzero common eigenvector of pinned toral vectors has a weight of the pinned torus
whose coordinates are the eigenvalues. -/
theorem pinned_eigen (d : GaloisPinningData F K G) {J : Type*}
    (U : J → ToralPoint (pinningDatum d) K) (m : J → K) {u : Additive (lieKernel G K)}
    (hu : u ≠ 0) (h : ∀ j, ⁅DiagramLieCoverTorus.vec d (U j), u⁆ = m j • u) :
    ∃ χ : characterLattice d.toSplitPinning.torus,
      weightSpace d.toSplitPinning.inclusion χ ≠ ⊥ ∧ ∀ j, U j χ = m j := by
  set e := Lie.kernelBaseChangeLinearEquiv F K G K
  have hu' : e.symm u ≠ 0 := by
    intro h0
    apply hu
    rw [← e.apply_symm_apply u, h0, LinearEquiv.map_zero]
  obtain ⟨χ, hχ, hm⟩ := exists_weight_of_eigen d.toSplitPinning.inclusion
    d.toSplitPinning.isSplitTorus (fun j => DiagramLieCoverTorus.tangent d (U j)) m hu'
    (fun j => by
      apply e.injective
      rw [Lie.kernelBaseChangeLinearEquiv_lie, LinearEquiv.map_smul, e.apply_symm_apply]
      exact h j)
  refine ⟨χ, hχ, fun j => ?_⟩
  rw [← DiagramLieCoverTorus.coord_tangent d (U j) χ]
  exact hm j

set_option maxRecDepth 4096 in
/-- A weight vector of `T_K` supplies the chart value as the eigenvalue of the extended
rational tangents; conversely a common eigenvector of these tangents in `Lie(G)(K)` has a
weight of `T_K` whose chart values are the eigenvalues. -/
theorem chart_eigen (i : T.toGrp ⟶ G)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange b).obj T).toGrp) (m : lieKernel T.toGrp F → K)
    {u : Additive (lieKernel G K)} (hu : u ≠ 0)
    (h : ∀ v, ⁅lieKernelMapLinear G (Algebra.ofId F K) (Additive.ofMul (Lie.targetMap i F v)), u⁆ =
      m v • u) :
    ∃ α : splitCharacters F K T,
      weightSpace (T := (CommGroupScheme.baseChange b).obj T)
        ((GroupScheme.baseChange b).map i) α ≠ ⊥ ∧ ∀ v, chartValue K v α = m v := by
  set e := Lie.kernelBaseChangeLinearEquiv F K G K
  have hu' : e.symm u ≠ 0 := by
    intro h0
    apply hu
    rw [← e.apply_symm_apply u, h0, LinearEquiv.map_zero]
  obtain ⟨α, hα, hm⟩ := exists_weight_of_eigen (T := (CommGroupScheme.baseChange b).obj T)
    ((GroupScheme.baseChange b).map i) hT (fun v => Lie.kernelFieldExtension (K := K) T.toGrp v)
    m hu' (fun v => by
      apply e.injective
      have ht := Lie.kernelFieldExtension_target (K := K) i v
      have h1 : Additive.ofMul (Lie.targetMap ((GroupScheme.baseChange b).map i) K
          (Lie.kernelFieldExtension (K := K) T.toGrp v)) =
          Additive.ofMul (Lie.kernelFieldExtension (K := K) G (Lie.targetMap i F v)) := by
        convert congrArg Additive.ofMul ht.symm using 1
      rw [Lie.kernelBaseChangeLinearEquiv_lie, LinearEquiv.map_smul, e.apply_symm_apply]
      have hA := (congrArg e h1).trans (kbcle_kernelFieldExtension (Lie.targetMap i F v))
      exact (congrArg (fun y => ⁅y, u⁆) hA).trans (h v))
  exact ⟨α, hα, hm⟩

end Chart

section ChartSeparation

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.X.hom]
  [LocallyOfFiniteType T.X.hom]

local instance torusBaseChangeAffine :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj T.toGrp).X.hom := by
  change IsAffineHom (Limits.pullback.snd T.X.hom (algebraBaseMap F K))
  infer_instance

variable (K) in
/-- The differential of a geometric character, as a linear form on the tangent space of the
base-changed torus. -/
def coordForm (χ : splitCharacters F K T) :
    Additive (lieKernel ((GroupScheme.baseChange b).obj T.toGrp) K) →ₗ[K] K where
  toFun ξ := StableToralClassProof.coord (T := (CommGroupScheme.baseChange b).obj T) ξ.toMul χ
  map_add' ξ ζ := DiagramLieCoverTorus.coord_mul (T := (CommGroupScheme.baseChange b).obj T)
    ξ.toMul ζ.toMul χ
  map_smul' c ξ := DiagramLieCoverTorus.coord_scale (T := (CommGroupScheme.baseChange b).obj T)
    c ξ.toMul χ

set_option maxHeartbeats 1000000 in
/-- The extended rational tangents span the tangent space of the base-changed torus. -/
theorem span_kernelFieldExtension :
    Submodule.span K (Set.range fun v : lieKernel T.toGrp F =>
      Additive.ofMul (Lie.kernelFieldExtension (K := K) T.toGrp v)) = ⊤ := by
  set f : lieKernel T.toGrp F → Additive (lieKernel ((GroupScheme.baseChange b).obj T.toGrp) K) :=
    fun v => Additive.ofMul (Lie.kernelFieldExtension (K := K) T.toGrp v) with hf
  set e := Lie.kernelBaseChangeLinearEquiv F K T.toGrp K
  have hef (v : lieKernel T.toGrp F) :
      e (f v) = lieKernelMapLinear T.toGrp (Algebra.ofId F K) (Additive.ofMul v) :=
    kbcle_kernelFieldExtension v
  rw [eq_top_iff]
  intro ξ _
  have h1 := Lie.mem_span_range_lieKernelMapLinear T.toGrp K (e ξ)
  have h4 : Submodule.span K (Set.range (lieKernelMapLinear T.toGrp (Algebra.ofId F K))) ≤
      (Submodule.span K (Set.range f)).map (e : _ →ₗ[K] _) := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    exact ⟨f y.toMul, Submodule.subset_span ⟨y.toMul, rfl⟩, hef y.toMul⟩
  obtain ⟨y, hy, hyeq⟩ := h4 h1
  rwa [e.injective hyeq] at hy

/-- A geometric character of a torus split over `K` is determined by its chart values. -/
theorem chartValue_ext [CharZero K]
    (hT : IsSplitTorus ((CommGroupScheme.baseChange b).obj T).toGrp)
    {α β : splitCharacters F K T} (h : ∀ v, chartValue K v α = chartValue K v β) : α = β := by
  have hform : coordForm K α = coordForm K β :=
    LinearMap.ext_on_range span_kernelFieldExtension (fun v => h v)
  by_contra hne
  obtain ⟨U, hU⟩ := exists_functional_ne hT (sub_ne_zero.mpr hne)
  obtain ⟨t, ht⟩ := exists_tangent_coord hT U
  have h3 := LinearMap.congr_fun hform (Additive.ofMul t)
  apply hU
  rw [map_sub, ← ht, ← ht]
  exact sub_eq_zero.mpr h3

end ChartSeparation

section Diagram

variable {D : DiagramPinned F K} {T : CommGroupScheme (Spec (CommRingCat.of F))}

set_option maxRecDepth 4096 in
/-- If one conjugator carries every rational tangent of a torus into the pinned torus, the
differential of each root of the torus is the coordinate function of a weight of the
pinned torus. -/
theorem chart_to_pinned (i : T.toGrp ⟶ D.group) (g : Lie.AffinePoints D.group K)
    (U : lieKernel T.toGrp F → ToralPoint D.datum K)
    (hU : ∀ v, AtTorus D g (Additive.ofMul (Lie.targetMap i F v)) (U v))
    {α : splitCharacters F K T} (hα : α ∈ rootSet K i) :
    ∃ χ : characterLattice D.pin.toSplitPinning.torus,
      weightSpace D.pin.toSplitPinning.inclusion χ ≠ ⊥ ∧ ∀ v, U v χ = chartValue K v α := by
  obtain ⟨u, hu, hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  set u1 := Lie.kernelBaseChangeLinearEquiv F K D.group K u
  have hu1 : u1 ≠ 0 := by
    intro h0
    apply hu0
    rw [← (Lie.kernelBaseChangeLinearEquiv F K D.group K).symm_apply_apply u]
    change (Lie.kernelBaseChangeLinearEquiv F K D.group K).symm u1 = 0
    rw [h0, LinearEquiv.map_zero]
  have hu2 : adjoint D.group K g u1 ≠ 0 := by
    intro h0
    apply hu1
    rw [← StableToralClassProof.adjoint_inv_apply g u1, h0, LinearMap.map_zero]
  refine pinned_eigen D.pin U (fun v => chartValue K v α) hu2 fun v => ?_
  rw [← (hU v), ← Lie.adjoint_lie K g, chart_bracket i v hu, LinearMap.map_smul]

set_option maxRecDepth 4096 in
/-- Conversely, each weight of the pinned torus with a nonzero weight space gives a weight
of `T_K` whose chart values are the corresponding pinned coordinates. -/
theorem pinned_to_chart (i : T.toGrp ⟶ D.group)
    (hT : IsSplitTorus ((CommGroupScheme.baseChange b).obj T).toGrp)
    (g : Lie.AffinePoints D.group K)
    (U : lieKernel T.toGrp F → ToralPoint D.datum K)
    (hU : ∀ v, AtTorus D g (Additive.ofMul (Lie.targetMap i F v)) (U v))
    {χ : characterLattice D.pin.toSplitPinning.torus}
    (hχ : weightSpace D.pin.toSplitPinning.inclusion χ ≠ ⊥) :
    ∃ α : splitCharacters F K T,
      weightSpace (T := (CommGroupScheme.baseChange b).obj T)
        ((GroupScheme.baseChange b).map i) α ≠ ⊥ ∧ ∀ v, chartValue K v α = U v χ := by
  obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hχ
  set e := Lie.kernelBaseChangeLinearEquiv F K D.group K
  set w1 := e w
  have hw1 : w1 ≠ 0 := by
    intro h0
    apply hw0
    rw [← e.symm_apply_apply w]
    change e.symm w1 = 0
    rw [h0, LinearEquiv.map_zero]
  have hb (U' : ToralPoint D.datum K) : ⁅DiagramLieCoverTorus.vec D.pin U', w1⁆ = U' χ • w1 := by
    change ⁅e (Langlands.Ngo.toralVector D.pin.toSplitPinning
      (DiagramLieCoverTorus.tangent D.pin U')), e w⁆ = _
    rw [← Lie.kernelBaseChangeLinearEquiv_lie]
    unfold Langlands.Ngo.toralVector
    rw [bracket_of_mem_weightSpace _ _ hw, LinearEquiv.map_smul]
    congr 1
    exact DiagramLieCoverTorus.coord_tangent D.pin U' χ
  set w2 := adjoint D.group K g⁻¹ w1
  have hw2 : w2 ≠ 0 := by
    intro h0
    apply hw1
    have := StableToralClassProof.adjoint_inv_apply g⁻¹ w1
    rw [inv_inv] at this
    rw [← this]
    change adjoint D.group K g w2 = 0
    rw [h0, LinearMap.map_zero]
  refine chart_eigen i hT (fun v => U v χ) hw2 fun v => ?_
  have hV : lieKernelMapLinear D.group (Algebra.ofId F K)
      (Additive.ofMul (Lie.targetMap i F v)) =
      adjoint D.group K g⁻¹ (DiagramLieCoverTorus.vec D.pin (U v)) := by
    rw [← (hU v), StableToralClassProof.adjoint_inv_apply]
  rw [hV, ← Lie.adjoint_lie K g⁻¹, hb, LinearMap.map_smul]

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 4096 in
/-- The pinned toral points of the rational tangents of a regular chart span all toral
points. -/
theorem mem_span_toral {z : D.lie} (C : LieTrace.RegularChart (G := D.group) z)
    (g : Lie.AffinePoints D.group K) (U : lieKernel C.T.toGrp F → ToralPoint D.datum K)
    (hU : ∀ v, AtTorus D g (Additive.ofMul (Lie.targetMap C.i F v)) (U v))
    {X : ToralPoint D.datum K} (hz : AtTorus D g z X) (U' : ToralPoint D.datum K) :
    U' ∈ Submodule.span K (Set.range U) := by
  have : IsAffineHom C.T.X.hom := IsClosedSubgroup.isAffineHom_source C.maximal.2.1
  have : IsClosedImmersion C.i.hom.hom.left := C.maximal.2.1
  have : LocallyOfFiniteType C.T.X.hom := by
    rw [← Over.w C.i.hom.hom]
    infer_instance
  set e := Lie.kernelBaseChangeLinearEquiv F K D.group K
  set ext := lieKernelMapLinear D.group (Algebra.ofId F K)
  set y := adjoint D.group K g⁻¹ (DiagramLieCoverTorus.vec D.pin U')
  have hzX : ext z = adjoint D.group K g⁻¹ (DiagramLieCoverTorus.vec D.pin X) := by
    rw [← hz, StableToralClassProof.adjoint_inv_apply]
  have hy0 : ⁅ext z, y⁆ = 0 := by
    rw [hzX, ← Lie.adjoint_lie K g⁻¹, IdentifiedCentralizersProof.vec_lie_vec, LinearMap.map_zero]
  set z' := Additive.ofMul (Lie.kernelFieldExtension (K := K) D.group z.toMul)
  have hz' : e z' = ext z := kbcle_kernelFieldExtension z.toMul
  have hzy : ⁅z', e.symm y⁆ = 0 := by
    apply e.injective
    rw [Lie.kernelBaseChangeLinearEquiv_lie, hz', e.apply_symm_apply, hy0, LinearEquiv.map_zero]
  have hmem := Lie.mem_elementCentralizerLie_of_lie_eq_zero _ z' (e.symm y) hzy
  have hrep := Lie.elementCentralizer_isRepresentedBy_baseChange (K := K) z.toMul C.i C.represents
  have hrange := SubgroupFunctor.lie_eq_range _ K _ hrep
  have hmem' : e.symm y ∈ LinearMap.range (Lie.targetMapLinear
      ((GroupScheme.baseChange b).map C.i) K) := by
    rw [← hrange]
    exact hmem
  obtain ⟨ξ, hξ⟩ := hmem'
  set Θ : Additive (lieKernel ((GroupScheme.baseChange b).obj C.T.toGrp) K) →ₗ[K]
      Additive (lieKernel D.group K) :=
    adjoint D.group K g ∘ₗ (e : _ →ₗ[K] _) ∘ₗ
      Lie.targetMapLinear ((GroupScheme.baseChange b).map C.i) K
  have hΘ (v : lieKernel C.T.toGrp F) :
      Θ (Additive.ofMul (Lie.kernelFieldExtension (K := K) C.T.toGrp v)) =
        DiagramLieCoverTorus.vec D.pin (U v) := by
    rw [← hU v]
    change adjoint D.group K g (e (Additive.ofMul (Lie.targetMap
      ((GroupScheme.baseChange b).map C.i) K (Lie.kernelFieldExtension (K := K) C.T.toGrp v)))) = _
    congr 1
    have ht := Lie.kernelFieldExtension_target (K := K) C.i v
    have h1 : Additive.ofMul (Lie.targetMap ((GroupScheme.baseChange b).map C.i) K
        (Lie.kernelFieldExtension (K := K) C.T.toGrp v)) =
        Additive.ofMul (Lie.kernelFieldExtension (K := K) D.group (Lie.targetMap C.i F v)) := by
      convert congrArg Additive.ofMul ht.symm using 1
    exact (congrArg e h1).trans (kbcle_kernelFieldExtension (Lie.targetMap C.i F v))
  have hvecU' : Θ ξ = DiagramLieCoverTorus.vec D.pin U' := by
    change adjoint D.group K g (e (Lie.targetMapLinear _ K ξ)) = _
    rw [hξ, e.apply_symm_apply]
    have := StableToralClassProof.adjoint_inv_apply g⁻¹ (DiagramLieCoverTorus.vec D.pin U')
    rwa [inv_inv] at this
  have hspan : ξ ∈ Submodule.span K (Set.range fun v : lieKernel C.T.toGrp F =>
      Additive.ofMul (Lie.kernelFieldExtension (K := K) C.T.toGrp v)) := by
    rw [span_kernelFieldExtension]
    trivial
  have h2 := Submodule.mem_map_of_mem (f := Θ) hspan
  rw [← Submodule.span_image, ← Set.range_comp, hvecU'] at h2
  have h3 : (Θ ∘ fun v : lieKernel C.T.toGrp F =>
      Additive.ofMul (Lie.kernelFieldExtension (K := K) C.T.toGrp v)) =
      DiagramLieCoverTorus.vec D.pin ∘ U := funext hΘ
  rw [h3, Set.range_comp, Submodule.span_image] at h2
  obtain ⟨U'', hU'', hvec⟩ := h2
  rwa [IdentifiedCentralizersProof.vec_injective D.pin hvec] at hU''

/-- Under a regular chart, the pinned coordinates of the rational tangents separate the
characters of the pinned torus. -/
theorem pinned_ext [CharZero K] {z : D.lie} (C : LieTrace.RegularChart (G := D.group) z)
    (g : Lie.AffinePoints D.group K) (U : lieKernel C.T.toGrp F → ToralPoint D.datum K)
    (hU : ∀ v, AtTorus D g (Additive.ofMul (Lie.targetMap C.i F v)) (U v))
    {X : ToralPoint D.datum K} (hz : AtTorus D g z X)
    {χ χ' : characterLattice D.pin.toSplitPinning.torus} (h : ∀ v, U v χ = U v χ') :
    χ = χ' := by
  let ev : ToralPoint D.datum K →ₗ[K] K :=
    { toFun := fun U' => U' χ - U' χ'
      map_add' := fun _ _ => by simp only [LinearMap.add_apply]; ring
      map_smul' := fun _ _ => by simp only [LinearMap.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  have hev : ∀ U' ∈ Submodule.span K (Set.range U), ev U' = 0 := by
    intro U' hU'
    induction hU' using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨v, rfl⟩ := hx
      exact sub_eq_zero.mpr (h v)
    | zero => exact LinearMap.map_zero ev
    | add x y _ _ hx hy => rw [LinearMap.map_add, hx, hy, add_zero]
    | smul c x _ hx => rw [LinearMap.map_smul, hx, smul_zero]
  by_contra hne
  obtain ⟨V, hV⟩ := exists_functional_ne D.pin.toSplitPinning.isSplitTorus (sub_ne_zero.mpr hne)
  apply hV
  rw [map_sub]
  exact sub_eq_zero.mpr (sub_eq_zero.mp (hev V (mem_span_toral C g U hU hz V)))

end Diagram

end Langlands.Endoscopy.LieKernel.NonstandardChangeRoots
