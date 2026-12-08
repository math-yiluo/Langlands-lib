import Langlands.Shimura.PEL.HarrisKottwitzAssembleWeilFrame

/-! # The factors of a full Weil-compatible frame -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj TensorProduct

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

universe u v w

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open Global Langlands.AbelianScheme Langlands.Shimura.PEL

private def splitProductLinearEquiv
    {C R₁ R₂ M₁ M₂ N₁ N₂ : Type*} [Semiring R₁] [Semiring R₂]
    [AddCommMonoid M₁] [AddCommMonoid M₂] [AddCommMonoid N₁] [AddCommMonoid N₂]
    [Module R₁ M₁] [Module R₂ M₂] [Module R₁ N₁] [Module R₂ N₂]
    (π : C → R₁ × R₂) (hπ : Function.Surjective π) (e : M₁ × M₂ ≃+ N₁ × N₂)
    (he : ∀ c x, e ((π c).1 • x.1, (π c).2 • x.2) = ((π c).1 • (e x).1, (π c).2 • (e x).2)) :
    {f : (M₁ ≃ₗ[R₁] N₁) × (M₂ ≃ₗ[R₂] N₂) // ∀ x, (f.1 x.1, f.2 x.2) = e x} := by
  have hFirst (x : M₁ × M₂) : e (x.1, 0) = ((e x).1, 0) := by
    obtain ⟨c, hc⟩ := hπ (1, 0)
    simpa only [hc, one_smul, zero_smul] using he c x
  have hSecond (x : M₁ × M₂) : e (0, x.2) = (0, (e x).2) := by
    obtain ⟨c, hc⟩ := hπ (0, 1)
    simpa only [hc, one_smul, zero_smul] using he c x
  let l₁ : M₁ →ₗ[R₁] N₁ :=
    { toFun := fun x => (e (x, 0)).1
      map_add' := fun x y => by
        simpa only [Prod.mk_add_mk, add_zero, Prod.fst_add] using
          congrArg Prod.fst (e.map_add (x, 0) (y, 0))
      map_smul' := fun a x => by
        obtain ⟨c, hc⟩ := hπ (a, 0)
        simpa only [hc, zero_smul, RingHom.id_apply] using congrArg Prod.fst (he c (x, 0)) }
  let l₂ : M₂ →ₗ[R₂] N₂ :=
    { toFun := fun x => (e (0, x)).2
      map_add' := fun x y => by
        simpa only [Prod.mk_add_mk, add_zero, Prod.snd_add] using
          congrArg Prod.snd (e.map_add (0, x) (0, y))
      map_smul' := fun a x => by
        obtain ⟨c, hc⟩ := hπ (0, a)
        simpa only [hc, zero_smul, RingHom.id_apply] using congrArg Prod.snd (he c (0, x)) }
  have hl₁ : Function.Bijective l₁ := by
    constructor
    · intro x y hxy
      have hzero := (congrArg Prod.snd (hFirst (x, 0))).trans
        (congrArg Prod.snd (hFirst (y, 0))).symm
      exact congrArg Prod.fst (e.injective (Prod.ext hxy hzero))
    · intro y
      obtain ⟨x, hx⟩ := e.surjective (y, 0)
      exact ⟨x.1, (congrArg Prod.fst (hFirst x)).trans (congrArg Prod.fst hx)⟩
  have hl₂ : Function.Bijective l₂ := by
    constructor
    · intro x y hxy
      have hzero := (congrArg Prod.fst (hSecond (0, x))).trans
        (congrArg Prod.fst (hSecond (0, y))).symm
      exact congrArg Prod.snd (e.injective (Prod.ext hzero hxy))
    · intro y
      obtain ⟨x, hx⟩ := e.surjective (0, y)
      exact ⟨x.2, (congrArg Prod.snd (hSecond x)).trans (congrArg Prod.snd hx)⟩
  refine ⟨(LinearEquiv.ofBijective l₁ hl₁, LinearEquiv.ofBijective l₂ hl₂), ?_⟩
  intro x
  have h₁ := congrArg Prod.fst (hFirst x)
  have h₂ := congrArg Prod.snd (hSecond x)
  exact Prod.ext h₁ h₂

variable (p : ℕ) [Fact p.Prime] {h : RationalProfiniteIntegerAdeleComparison}
  (hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p)

local notation "Af" => FiniteAdeles ℚ
local notation "Away" => PrimeToFiniteAdeles p
local notation "splitCoefficients" => finiteAdelesPrimeAwayEquiv p

section Twist

variable (R : Type u) [CommRing R]

local notation "splitTwist" => TateTwist.Divisibility.rationalPrimeAwayEquiv R p

/-- The prime and away projections of a finite-adelic twist trivialization
are trivializations over their respective scalar rings. -/
def splitTwistTrivialization :
    letI := TateTwist.Divisibility.finiteAdeleModule R (fun _ => True) h
    letI := TateTwist.Divisibility.primeToFiniteAdeleModule R hAway
    ∀ t : Af ≃ₗ[Af] TateTwist.Divisibility.RationalFull R,
    {f : (ℚ_[p] ≃ₗ[ℚ_[p]] TateTwist.Rational R p) ×
      (Away ≃ₗ[Away] TateTwist.Divisibility.RationalAway R p) //
      ∀ a : Af, (f.1 (splitCoefficients a).1, f.2 (splitCoefficients a).2) = splitTwist (t a)} := by
  letI := TateTwist.Divisibility.finiteAdeleModule R (fun _ => True) h
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule R hAway
  intro t
  let e := ((splitCoefficients).symm.toAddEquiv.trans t.toAddEquiv).trans (splitTwist).toAddEquiv
  have hs (a : Af) (z : ℚ_[p] × Away) :
      e ((splitCoefficients a).1 • z.1, (splitCoefficients a).2 • z.2) =
        ((splitCoefficients a).1 • (e z).1, (splitCoefficients a).2 • (e z).2) := by
    have hmul :
        splitCoefficients (a * (splitCoefficients).symm z) =
          ((splitCoefficients a).1 • z.1, (splitCoefficients a).2 • z.2) := by
      rw [map_mul, AlgEquiv.apply_symm_apply]
      rfl
    rw [← hmul]
    change splitTwist (t ((splitCoefficients).symm
      (splitCoefficients (a * (splitCoefficients).symm z)))) = _
    rw [AlgEquiv.symm_apply_apply]
    have ht := congrArg splitTwist (t.map_smul a ((splitCoefficients).symm z))
    change splitTwist (t (a * (splitCoefficients).symm z)) =
      splitTwist (TateTwist.Divisibility.finiteAdeleAction R (fun _ => True) h a
        (t ((splitCoefficients).symm z))) at ht
    rwa [rationalTwistPrimeAwayEquiv_finiteAdeleAction p hAway] at ht
  let f := splitProductLinearEquiv splitCoefficients (AlgEquiv.surjective splitCoefficients) e hs
  refine ⟨f.1, fun a => (f.2 (splitCoefficients a)).trans ?_⟩
  change splitTwist (t ((splitCoefficients).symm (splitCoefficients a))) = splitTwist (t a)
  rw [AlgEquiv.symm_apply_apply]

end Twist

section Tensor

variable (B : Type v) [Ring B] [Algebra ℚ B]

private theorem tensorProjections_surjective :
    Function.Surjective (fun b : B ⊗[ℚ] Af =>
      (primeTensorProjection p B b, awayTensorProjection p B b)) := by
  let e := (TensorProduct.congr (LinearEquiv.refl ℚ B) (splitCoefficients).toLinearEquiv).trans
    (TensorProduct.prodRight ℚ ℚ B ℚ_[p] Away)
  have he (b : B ⊗[ℚ] Af) : e b = (primeTensorProjection p B b, awayTensorProjection p B b) := by
    induction b using TensorProduct.inductionOn with
    | tmul b a => rfl
    | add b c hb hc =>
      simp only [map_add]
      rw [hb, hc]
      rfl
  intro z
  obtain ⟨b, hb⟩ := e.surjective z
  exact ⟨b, (he b).symm.trans hb⟩

variable {S : Scheme.{u}} (A : AbelianScheme S) (T : Over S)
  (i : B →ₐ[ℚ] Rationalization.End A)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]

local notation "splitSource" => adelicTensorPrimeAwayEquiv p V
local notation "splitTate" =>
  GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv A.toGrp T p

private def splitTateFrame :
    letI := scalarExtensionAlgebraModule B V ℚ_[p]
    letI := scalarExtensionAlgebraModule B V Away
    letI := scalarExtensionAlgebraModule B V Af
    letI := primeTateAlgebraModule p B A T i
    letI := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
    letI := Tate.finiteAdeleAlgebraModule A T (fun _ => True) h i
    ∀ frame : (Af ⊗[ℚ] V) ≃ₗ[B ⊗[ℚ] Af] Tate.RationalFull A T,
    {f : ((ℚ_[p] ⊗[ℚ] V) ≃ₗ[B ⊗[ℚ] ℚ_[p]] Tate.PrimeAdic.Rational A T p) ×
      ((Away ⊗[ℚ] V) ≃ₗ[B ⊗[ℚ] Away] Tate.RationalAway A T p) //
      ∀ x : Af ⊗[ℚ] V, (f.1 (splitSource x).1, f.2 (splitSource x).2) = splitTate (frame x)} := by
  letI := scalarExtensionAlgebraModule B V ℚ_[p]
  letI := scalarExtensionAlgebraModule B V Away
  letI := scalarExtensionAlgebraModule B V Af
  letI := primeTateAlgebraModule p B A T i
  letI := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
  letI := Tate.finiteAdeleAlgebraModule A T (fun _ => True) h i
  intro frame
  let e := ((splitSource).symm.toAddEquiv.trans frame.toAddEquiv).trans (splitTate).toAddEquiv
  let π (b : B ⊗[ℚ] Af) := (primeTensorProjection p B b, awayTensorProjection p B b)
  have he (b : B ⊗[ℚ] Af) (z : (ℚ_[p] ⊗[ℚ] V) × (Away ⊗[ℚ] V)) :
      e ((π b).1 • z.1, (π b).2 • z.2) = ((π b).1 • (e z).1, (π b).2 • (e z).2) := by
    have hsrc := adelicTensorPrimeAwayEquiv_algebraAction p B V b ((splitSource).symm z)
    rw [LinearEquiv.apply_symm_apply] at hsrc
    change splitSource (scalarExtensionAlgebraAction B V Af b ((splitSource).symm z)) =
      ((π b).1 • z.1, (π b).2 • z.2) at hsrc
    rw [← hsrc]
    change splitTate (frame ((splitSource).symm
      (splitSource (scalarExtensionAlgebraAction B V Af b ((splitSource).symm z))))) = _
    rw [LinearEquiv.symm_apply_apply]
    have hη := congrArg splitTate (frame.map_smul b ((splitSource).symm z))
    change splitTate (frame (scalarExtensionAlgebraAction B V Af b ((splitSource).symm z))) =
      splitTate (Tate.finiteAdeleAlgebraAction A T (fun _ => True) h i b (frame ((splitSource).symm z)))
      at hη
    rwa [rationalTatePrimeAwayEquiv_algebraAction p B A T i hAway] at hη
  let f := splitProductLinearEquiv π (tensorProjections_surjective p B) e he
  refine ⟨f.1, fun x => (f.2 (splitSource x)).trans ?_⟩
  change splitTate (frame ((splitSource).symm (splitSource x))) = splitTate (frame x)
  rw [LinearEquiv.symm_apply_apply]

end Tensor

section Frame

open Langlands.AlgebraicGeometry.Picard Langlands.Scheme.Modules Langlands.SchemeModule

variable (preservation : pullbackTensorComparisonIsIsoStatement.{u})
  (composition : PullbackTensorCompositionStatement.{u})
  (unitCoherence : PullbackTensorUnitCoherenceStatement.{u})
  (associativity : ExplicitPullbackTensorAssociativityStatement.{u})
  (comparison : TensorMonoidalLeftUnitorComparisonStatement.{u})
  (symmetry : PullbackTensorSymmetryStatement.{u})
  (stability : PicardZeroPullbackStatement.{u})
  {S : Scheme.{u}} [QuasiSeparatedSpace S] {A : AbelianScheme S}
  (hA : HasDualScheme A) (geometryA : DualSchemeGeometry A hA)
  (MA : LineBundle ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (evaluationA : tensorObj (poincareFamily A hA).obj.carrier MA.obj ≅
    structureSheaf ((relativeSpace A.X.hom).obj (dualScheme A hA)))
  (compatibility : RelativeFiniteWeilTransitionStatement.{u}) (T : Over S)
  (lam : Hom0 A (dualAbelianSchemeFromEvaluation A hA geometryA preservation MA
    evaluationA stability composition unitCoherence associativity comparison symmetry))
  (B : Type v) [Ring B] [Algebra ℚ B] (i : B →ₐ[ℚ] Rationalization.End A)
  (V : Type w) [AddCommGroup V] [Module ℚ V] [Module B V] [IsScalarTower ℚ B V]
  (ψ : LinearMap.BilinForm ℚ V)

local notation "splitSource" => adelicTensorPrimeAwayEquiv p V
local notation "splitTate" =>
  GroupScheme.Tate.PrimeComparison.rationalPrimeAwayEquiv A.toGrp T p
local notation "primeForm" => primeRationalWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility T p lam
local notation "awayForm" => awayAdelicWeilAlongHom0BilinearMap preservation composition
  unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
  compatibility T lam hAway
local notation "PrimeFrame" => PrimeWeilHom0Frame p preservation composition unitCoherence
  associativity comparison symmetry stability hA geometryA MA evaluationA compatibility T lam B i V ψ
local notation "AwayFrame" => AwayWeilHom0Frame p hAway preservation composition unitCoherence
  associativity comparison symmetry stability hA geometryA MA evaluationA compatibility T lam B i V ψ
local notation "FullFrame" => AdelicWeilHom0Frame preservation composition unitCoherence
  associativity comparison symmetry stability hA geometryA MA evaluationA compatibility T lam B i V ψ h

/-- A full Weil-compatible frame induces a frame at the prime and a frame
away from the prime, with the displayed projections of the full map. -/
def splitWeilHom0Frame (frame : FullFrame) :
    {f : PrimeFrame × AwayFrame //
      ∀ x : Af ⊗[ℚ] V, (f.1.1 (splitSource x).1, f.2.1 (splitSource x).2) = splitTate (frame.1 x)} := by
  letI := scalarExtensionAlgebraModule B V ℚ_[p]
  letI := scalarExtensionAlgebraModule B V Away
  letI := scalarExtensionAlgebraModule B V Af
  letI := primeTateAlgebraModule p B A T i
  letI := Tate.primeToFiniteAdeleAlgebraModule A T hAway i
  letI := Tate.finiteAdeleAlgebraModule A T (fun _ => True) h i
  letI := GroupScheme.Tate.primeToFiniteAdeleModule A.toGrp T hAway
  letI := TateTwist.Divisibility.primeToFiniteAdeleModule Γ(T.left, ⊤) hAway
  letI := TateTwist.Divisibility.finiteAdeleModule Γ(T.left, ⊤) (fun _ => True) h
  let f := splitTateFrame p hAway B A T i V frame.1
  have hForm : FormCompatible (ψ.baseChange ℚ_[p]) primeForm f.1.1 ∧
      FormCompatible (ψ.baseChange Away) awayForm f.1.2 := by
    obtain ⟨t, ht⟩ := frame.2
    let g := splitTwistTrivialization p hAway Γ(T.left, ⊤) t
    have hsplit (x y : Af ⊗[ℚ] V) :
        (primeForm (f.1.1 (splitSource x).1) (f.1.1 (splitSource y).1),
          awayForm (f.1.2 (splitSource x).2) (f.1.2 (splitSource y).2)) =
        (g.1.1 (ψ.baseChange ℚ_[p] (splitSource x).1 (splitSource y).1),
          g.1.2 (ψ.baseChange Away (splitSource x).2 (splitSource y).2)) := by
      have hxy := congrArg (TateTwist.Divisibility.rationalPrimeAwayEquiv Γ(T.left, ⊤) p) (ht x y)
      rw [rationalPrimeAwayEquiv_adelicWeilAlongHom0BilinearMap preservation composition
        unitCoherence associativity comparison symmetry stability hA geometryA MA evaluationA
        compatibility T p lam h hAway, ← f.2 x, ← f.2 y, ← g.2,
        adelicTensorPrimeAwayEquiv_baseChange] at hxy
      exact hxy
    constructor
    · refine ⟨g.1.1, fun x y => ?_⟩
      have he := congrArg Prod.fst (hsplit ((splitSource).symm (x, 0)) ((splitSource).symm (y, 0)))
      simpa only [LinearEquiv.apply_symm_apply] using he
    · refine ⟨g.1.2, fun x y => ?_⟩
      have he := congrArg Prod.snd (hsplit ((splitSource).symm (0, x)) ((splitSource).symm (0, y)))
      simpa only [LinearEquiv.apply_symm_apply] using he
  exact ⟨(⟨f.1.1, hForm.1⟩, ⟨f.1.2, hForm.2⟩), f.2⟩

end Frame

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
