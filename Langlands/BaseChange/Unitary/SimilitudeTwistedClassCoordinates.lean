import Langlands.BaseChange.Unitary.SimilitudeTwistedNormOne
import Langlands.BaseChange.Unitary.SimilitudeTwistedAdelicWitness
import Langlands.BaseChange.Unitary.SimilitudeTwistedRationalGram
import Langlands.BaseChange.Unitary.SimilitudeCyclicNormResolutionProof
import Langlands.BaseChange.Unitary.SimilitudeNormFibreClassLocalization

/-! # Norm coordinates on the upper adelic fibre -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.CentralSimple
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.SU3Root (conjugation conjugation_unique)
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option maxRecDepth 2500
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

section Relations

variable {X : Type} [Group X] {Γ : Subgroup X} {θ : X →* X} {p : X → Prop}
  {k K P M : Type} [Field k] [NumberField k] [Field K] [NumberField K]
  [Field P] [NumberField P] [Algebra k K] [Algebra K P] [FiniteDimensional K P]
  [Field M] [NumberField M] [Algebra k M] [Algebra.IsQuadraticExtension k M] {n l : ℕ}

private theorem coordinates_of_relations (a : SimilitudeNormCohomologyMaps k K P M n l)
    (R : X → SimilitudeRationalNormCohomology k K P → Prop)
    (A : X → SimilitudeAdelicNormCohomology k K P → Prop)
    (hr : ∀ x, x ∈ Γ → p x → ∃ c, R x c)
    (ha : ∀ x, p x → ∃ c, A x c)
    (ir : ∀ {x y c d}, R x c → R y d → (IsTwistedConjugate Γ θ x y ↔ c = d))
    (ia : ∀ {x y c d}, A x c → A y d → (IsTwistedConjugate ⊤ θ x y ↔ c = d))
    (hl : ∀ {x c}, R x c → A x (a.localization c))
    (he : ∀ {x c}, p x → A x (a.localization c) → ∃ y, y ∈ Γ ∧ p y ∧ R y c) :
    ∃ C : SimilitudeClassNormCoordinates a Γ θ p,
      ∀ x (hx : p x), A x (C.adelic (Quotient.mk _ ⟨x, hx⟩)) := by
  let r (x : {x // x ∈ Γ ∧ p x}) := (hr x.val x.property.1 x.property.2).choose
  let b (x : {x // p x}) := (ha x.val x.property).choose
  have hr' (x : {x // x ∈ Γ ∧ p x}) : R x.val (r x) :=
    (hr x.val x.property.1 x.property.2).choose_spec
  have ha' (x : {x // p x}) : A x.val (b x) := (ha x.val x.property).choose_spec
  refine ⟨⟨Quotient.lift r (fun x y h => (ir (hr' x) (hr' y)).mp h),
    Quotient.lift b (fun x y h => (ia (ha' x) (ha' y)).mp h), ?_, ?_, ?_, ?_⟩,
    fun x hx => ha' ⟨x, hx⟩⟩
  · intro x y
    exact Quotient.inductionOn₂ x y fun u v h => Quotient.sound ((ir (hr' u) (hr' v)).mpr h)
  · intro x y
    exact Quotient.inductionOn₂ x y fun u v h => Quotient.sound ((ia (ha' u) (ha' v)).mpr h)
  · intro q
    exact Quotient.inductionOn q fun x =>
      (ia (hl (hr' x)) (ha' ⟨x.val, x.property.2⟩)).mp (IsTwistedConjugate.refl _ _ _)
  · intro q c
    refine Quotient.inductionOn q fun x h => ?_
    change a.localization c = b x at h
    obtain ⟨y, hy, hp, hc⟩ := he x.property (h.symm ▸ ha' x)
    exact ⟨Quotient.mk _ ⟨y, hy, hp⟩, (ir (hr' ⟨y, hy, hp⟩) hc).mp (IsTwistedConjugate.refl _ _ _)⟩

end Relations

variable {k M L B K P : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  [Field K] [NumberField K] [Field P] [NumberField P]
  [Algebra k K] [Algebra K P] [Algebra M P] [Algebra k P]
  [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsQuadraticExtension K P]
  [FiniteDimensional k K] [FiniteDimensional K P]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)

local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
local notation "H" => restrictedSimilitudeGroup D.basis s L
local notation "j" => AffineWeil.unit k L G
local notation "τ" => unitGaloisAut k L G D.generator
local notation "θ" => (normOneAut k τ).toMonoidHom
local notation "Y" => normOneSubgroup k H
local notation "Γ" => rationalNormOneSubgroup k H
local notation "E[" R "]" => upperGramPoints D.basis s L R
local notation "p[" g "]" => fun x : Y => IsSimilitudeAdelicNormClass j τ l g x.val
local notation "ι" => Algebra.ofId k (Adeles k)
local notation "er" => normQuotientEquivRational k K P
local notation "ea" => normQuotientEquivAdelic k K P

variable {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  (C : SimilitudeRegularCentralizerFields D K P g)

local notation "Ref" => GramReference (R := k) (K := K) C.centralizer D.generator l

omit [IsScalarTower k M P] [FiniteDimensional k K] in
/-- An adelic point in the fibre determines a solvable rational ambient norm problem. -/
theorem exists_twistedGramReference {y : Y} (hy : p[g] y) :
    ResolutionDescent k K P L k D.generator l ∧
    ResolutionDescent k K P L (Adeles k) D.generator l ∧ Nonempty Ref := by
  let : IsSimpleRing B := D.simple
  let f := (Subalgebra.val _).comp C.centralizer.toAlgHom
  have hf := isField_tensor_of_division f D.divisionAfterExtension
  obtain ⟨hk, ha, h⟩ := cyclicNormResolution k K P L D.generator l D.cyclic hf
  obtain ⟨w⟩ := exists_adelicTwistedGram D C hy
  obtain ⟨u, hu⟩ := exists_gramDiagonal (K := K) (R := k) C.centralizer
  obtain ⟨b, d, hb, hd⟩ := h u (hu.resolution_eq C.involutionNorm)
    ⟨_, w.isAmbientCyclicNorm D.cyclic (hu.map ι)⟩
  exact ⟨hk, ha, ⟨b, d, ⟨u, hu, hb⟩, hd⟩⟩


omit [IsScalarTower k M P] [FiniteDimensional k K] [Algebra.IsQuadraticExtension K P] in
private theorem localizeTwistedGram (r : Ref) (a : SimilitudeNormCohomologyMaps k K P M n l)
    {x : RationalGroupPoints k H}
    {c : SimilitudeRationalNormCohomology k K P}
    (hx : IsTwistedGramCoordinate r (E[k] x) ((er).symm c)) :
    IsTwistedGramCoordinate (r.map ι) (E[Adeles k] (rational k H x)) ((ea).symm (a.localization c)) := by
  have hl := normQuotientMap_rational_adelic k K P a ((er).symm c)
  rw [MulEquiv.apply_symm_apply] at hl
  have he : E[Adeles k] (rational k H x) = _ := upperGramPoints_map D.basis s L (ι) x
  rw [he, ← hl, MulEquiv.symm_apply_apply]
  exact IsTwistedGramCoordinate.map (K := K) (P := P) (ι) hx

omit [IsScalarTower k M P] [FiniteDimensional k K] in
private theorem realizeTwistedGram (r : Ref) (a : SimilitudeNormCohomologyMaps k K P M n l)
    (hk : ResolutionDescent k K P L k D.generator l)
    {x : Y} {c : SimilitudeRationalNormCohomology k K P}
    (hx : IsTwistedGramCoordinate (r.map ι) (E[Adeles k] x.val) ((ea).symm (a.localization c))) :
    ∃ y : RationalGroupPoints k H, IsTwistedGramCoordinate r (E[k] y) ((er).symm c) := by
  let : FiniteDimensional M B := .of_finrank_pos (D.degree ▸ pow_pos D.rank_pos 2)
  let : Algebra.IsCentral M B := D.central
  let : IsSimpleRing B := D.simple
  have hs (m : M) : (s) (algebraMap M B m) = algebraMap M B (conjugation k M m) := by
    rw [← conjugation_unique k M _ (cmConjugation_ne_one k M)]
    exact D.involution.onCenter m
  have hl := normQuotientMap_rational_adelic k K P a ((er).symm c)
  rw [MulEquiv.apply_symm_apply] at hl
  rw [← hl, MulEquiv.symm_apply_apply] at hx
  obtain ⟨z, hz⟩ := GramReference.realize_rational hs D.cmDisjoint C.involutionNorm
    D.cyclic r hk ((er).symm c) hx
  obtain ⟨y, rfl⟩ := (E[k]).surjective z
  exact ⟨y, hz⟩

theorem similitudeTwist_period : (τ) ^ l = 1 := by
  rw [← unitGaloisAutHom_apply, ← _root_.map_pow, D.cyclic.pow_eq_one, _root_.map_one]

set_option maxHeartbeats 2300000 in
omit [IsScalarTower k M P] [FiniteDimensional k K] in
/-- Both class sets embed in the norm quotients, compatibly with localization.
The adelic embedding is given by the chosen reference. -/
theorem exists_twistedClassNormCoordinates (r : Ref) (a : SimilitudeNormCohomologyMaps k K P M n l)
    (hk : ResolutionDescent k K P L k D.generator l)
    (ha : ResolutionDescent k K P L (Adeles k) D.generator l) :
    ∃ q : SimilitudeClassNormCoordinates a Γ θ p[g],
      ∀ x (hx : p[g] x), IsTwistedGramCoordinate (r.map ι) (E[Adeles k] x.val)
        ((ea).symm (q.adelic (Quotient.mk _ ⟨x, hx⟩))) := by
  let R (x : Y) (c : SimilitudeRationalNormCohomology k K P) :=
    ∃ y : RationalGroupPoints k H, rationalNormOne k H y = x ∧
      IsTwistedGramCoordinate r (E[k] y) ((er).symm c)
  let A (x : Y) (c : SimilitudeAdelicNormCohomology k K P) :=
    IsTwistedGramCoordinate (r.map ι) (E[Adeles k] x.val) ((ea).symm c)
  have ia {x y c d} (hx : A x c) (hy : A y d) :
      IsTwistedConjugate ⊤ θ x y ↔ c = d := by
    rw [← upperGramPoints_adelicTwist_iff D x y,
      IsTwistedGramCoordinate.isTwistedConjugate_iff C.involutionNorm D.cyclic ha hx hy,
      MulEquiv.apply_eq_iff_eq]
  refine coordinates_of_relations («Γ» := Γ) («θ» := θ) (p := p[g]) a R A ?_ ?_ ?_ ia ?_ ?_
  · rintro _ ⟨y, rfl⟩ hy
    obtain ⟨w⟩ := exists_rationalTwistedGram D C (y := y) hy
    obtain ⟨c, hc⟩ := exists_twistedGramCoordinate r C.involutionNorm D.cyclic hk w
    refine ⟨er c, y, rfl, ?_⟩
    rw [MulEquiv.symm_apply_apply]
    exact hc
  · intro x hx
    obtain ⟨w⟩ := exists_adelicTwistedGram D C (y := x.val) hx
    obtain ⟨c, hc⟩ := exists_twistedGramCoordinate (r.map ι) C.involutionNorm D.cyclic ha w
    refine ⟨ea c, ?_⟩
    unfold A
    rw [MulEquiv.symm_apply_apply]
    exact hc
  · rintro _ _ c d ⟨x, rfl, hx⟩ ⟨y, rfl, hy⟩
    rw [← upperGramPoints_rationalTwist_iff D x y,
      IsTwistedGramCoordinate.isTwistedConjugate_iff C.involutionNorm D.cyclic hk hx hy,
      MulEquiv.apply_eq_iff_eq]
  · rintro _ c ⟨x, rfl, hx⟩
    exact localizeTwistedGram D C r a hx
  · intro x c hx h
    obtain ⟨y, hy⟩ := realizeTwistedGram D C r a hk (x := x) (c := c) h
    have hv : A (rationalNormOne k H y) (a.localization c) := localizeTwistedGram D C r a hy
    have hxy := (ia h hv).mpr rfl
    have hp := isSimilitudeAdelicNormClass_of_twistedConjugate j τ l
      (similitudeTwist_period D) g (y := x) (z := rationalNormOne k H y) hx hxy
    exact ⟨rationalNormOne k H y, ⟨y, rfl⟩, hp, y, rfl, hy⟩

end Langlands.BaseChange.Unitary
