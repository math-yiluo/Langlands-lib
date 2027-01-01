import Langlands.Endoscopy.Classification.LocalPrincipalNormRows
import Langlands.Endoscopy.SimultaneousTransfer.MatchingCovariance
import Langlands.Endoscopy.SimultaneousTransfer.StableRepresentatives

/-! # Representatives and transfer factors in the rational row family -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open Langlands.GroupScheme SimultaneousTransfer Weighted Weighted.MatchingFibresCount
open scoped PointInstances
universe u g r
namespace NormRows

private theorem move {G X I J : Type*} [Group G] {B : TwistedSpace G X}
    {U : Set X} {p : I → X} {q : J → X} (h : MatchingRepresentatives B ⊤ U p)
    (e : I ≃ J) (he : ∀ i, B.IsConjugate ⊤ (p i) (q (e i)))
    (hm : ∀ i, q (e i) ∈ U) : MatchingRepresentatives B ⊤ U q where
  mem j := by
    obtain ⟨i, rfl⟩ := e.surjective j
    exact hm i
  covers x hx := by
    obtain ⟨i, hi⟩ := h.covers x hx
    exact ⟨e i, isConjugate_trans B (isConjugate_symm B (he i)) hi⟩
  separates j k hjk := by
    obtain ⟨i, rfl⟩ := e.surjective j
    obtain ⟨l, rfl⟩ := e.surjective k
    exact congrArg e (h.separates i l (isConjugate_trans B (he i)
      (isConjugate_trans B hjk (isConjugate_symm B (he l)))))

private theorem reindex {G X I J : Type*} [Group G] {B : TwistedSpace G X}
    {U : Set X} {p : I → X} {q : J → X} (h : MatchingRepresentatives B ⊤ U p)
    (e : I ≃ J) (he : ∀ i, q (e i) = p i) : MatchingRepresentatives B ⊤ U q :=
  move h e (fun i => ⟨1, trivial, (conj_one B _).trans (he i).symm⟩)
    (fun i => (he i).symm ▸ h.mem i)

section
variable {F : Type u} [Field F] {H : GroupScheme (Spec (CommRingCat.of F))} {φ : H ≅ H}

private theorem stable_list (δ : Regular φ) (D : StableRepresentatives φ δ) :
    MatchingRepresentatives (rationalTwist φ) ⊤ {y | geometricConjugate φ δ.val y}
      (fun y : D.reps => y.val.val) where
  mem i := D.stable i.val i.property
  covers x hx := by
    obtain ⟨y, hy, t, ht⟩ := D.covers x hx
    exact ⟨⟨y, hy⟩, t, trivial, ht⟩
  separates i j hij := by
    obtain ⟨t, _, ht⟩ := hij
    exact Subtype.ext (D.unique i.val i.property j.val j.property t ht)

private theorem geometric_of_conj {p q : rationalPoints H}
    (h : (rationalTwist φ).IsConjugate ⊤ p q) : geometricConjugate φ p q := by
  obtain ⟨t, _, rfl⟩ := h
  rw [StableRepresentatives.geometricConjugate_iff]
  exact ⟨_, (StableRepresentatives.conj_ext φ t p).symm⟩

private theorem changed {A : LocalGroup.{g}} {θ : MulAut A.X} (e : OrbitModel A θ φ)
    {x y : Orbit A θ}
    (h : x.Corresponds (θ := θ) (τ := θ) (ContinuousMulEquiv.refl _) (fun _ => rfl) y) :
    (rationalTwist φ).IsConjugate ⊤ (e.e x.point) (e.e y.point) := by
  obtain ⟨t, ht, _⟩ := h.2
  exact ⟨e.e t, trivial, (e.action t x.point).symm.trans (congrArg e.e ht.symm)⟩
end

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] [IsAffineHom G.X.hom]
    [IsAffine H.X.left] [LocallyOfFiniteType H.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {P : Source α} {E : Auxiliary (Iso.refl H) (Iso.refl H)} {S : Stable E}
    {N : NormData α (Iso.refl H)} (M : Rational.MatchingData N P S)
    {A : LocalGroup.{g}} {B : LocalGroup.{r}} {θ : MulAut A.X}
    (C : OrbitChart (Rational.group P.dg) A (rationalPoints.mapEquiv α) θ)
    (J : OrbitChart (Rational.group S.dg) B 1 1)

private structure Lists (δ : N.rows E) (R : Row A B θ) : Prop where
  src : MatchingRepresentatives (rationalTwist α) ⊤ (N.locus E δ.val)
    (fun x : R.source => C.e.symm x.val.point)
  tgt : MatchingRepresentatives (rationalTwist (Iso.refl H)) ⊤
    {y | geometricConjugate (Iso.refl H) δ.val.val y} (fun y : R.target => J.e.symm y.val.point)
  factor : ∀ x : R.source, (R.factor x.val : ℂ) =
    N.twistRoot * N.extend E M.factors.Δ δ.val (C.e.symm x.val.point)

omit [CharZero F] in
private theorem factor_conj (δ : N.rows E) {p q : rationalPoints G}
    (hp : (rationalTwist α).IsConjugate ⊤ p q) :
    N.extend E M.factors.Δ δ.val q = N.extend E M.factors.Δ δ.val p := by
  obtain ⟨g, _, rfl⟩ := hp
  have h : geometricConjugate (Iso.refl H) (E.includeCenter 1 * δ.val.val) δ.val.val := by
    rw [map_one, one_mul]
    exact geometric_of_conj ⟨1, trivial, conj_one _ _⟩
  simpa only [map_one, inv_one, Units.val_one, M.trivial, MonoidHom.one_apply, one_mul]
    using M.factors.law δ.val δ.val 1 h g p

variable {M C J}

omit [CharZero F] in
private theorem Lists.over {δ : N.rows E} {R : Row A B θ} (L : Lists M C J δ R) :
    R.OverNorm N C.sourceModel J.targetModel δ.val.val := by
  refine ⟨?_, ?_, ?_⟩
  · have h : N.Strong (E.project δ.val.val) := δ.property
    rwa [M.ordinary.project] at h
  · intro x hx
    have h := (L.src.mem ⟨x, hx⟩).2.2
    rw [M.ordinary.project] at h
    exact h
  · intro y hy
    obtain ⟨t, h⟩ := L.tgt.mem ⟨y, hy⟩
    exact ⟨t, trivial, h⟩

omit [CharZero F] in
private theorem Lists.change {δ : N.rows E} {R T : Row A B θ} (L : Lists M C J δ R)
    (c : R.Change (θ := θ) (τ := θ) (ContinuousMulEquiv.refl _) (fun _ => rfl)
      (ContinuousMulEquiv.refl _) T) : Lists M C J δ T := by
  have hs (x : R.source) : (rationalTwist α).IsConjugate ⊤
      (C.e.symm x.val.point) (C.e.symm (c.src x).val.point) :=
    changed C.sourceModel (c.twisted x)
  have ht (y : R.target) : (rationalTwist (Iso.refl H)).IsConjugate ⊤
      (J.e.symm y.val.point) (J.e.symm (c.tgt y).val.point) :=
    changed J.targetModel (c.stable y)
  refine ⟨move L.src c.src hs ?_, move L.tgt c.tgt ht ?_, ?_⟩
  · intro x
    rw [← NormData.extend_ne_zero_iff M.factors.Δ, factor_conj M δ (hs x),
      NormData.extend_ne_zero_iff]
    exact L.src.mem x
  · intro y
    exact geometricConjugate.trans (L.tgt.mem y) (geometric_of_conj (ht y))
  · intro x
    obtain ⟨i, rfl⟩ := c.src.surjective x
    rw [← c.factor, L.factor, factor_conj M δ (hs i)]

variable (M C J) [SecondCountableTopology A.X] [SecondCountableTopology B.X]

set_option maxHeartbeats 1200000 in
private theorem lists_base (δ : N.rows E) :
    Lists M C J δ ((Rational.row M.factors M.trivial M.sourceConverges M.ordinary
      M.targetConverges M.reps δ).push C J) := by
  let R := Rational.row M.factors M.trivial M.sourceConverges M.ordinary
    M.targetConverges M.reps δ
  let e := ((M.reps δ).reps.equivMap (Rational.source P M.trivial M.sourceConverges)).trans
    (R.source.equivMap C.embed)
  let f := ((S.representatives δ.val).reps.equivMap
    (Rational.target M.ordinary M.targetConverges)).trans (R.target.equivMap J.embed)
  refine ⟨reindex (M.reps δ).classes e ?_,
    reindex (stable_list δ.val (S.representatives δ.val)) f ?_, ?_⟩
  · exact fun i => C.e.symm_apply_apply i.val.val
  · exact fun i => J.e.symm_apply_apply i.val.val
  · intro x
    obtain ⟨i, rfl⟩ := e.surjective x
    change ((R.push C J).factor (C.push (Rational.source P M.trivial M.sourceConverges i.val)) :
      ℂ) = N.twistRoot * N.extend E M.factors.Δ δ.val (C.e.symm (C.e i.val.val))
    rw [Row.factor_push, C.e.symm_apply_apply]
    exact Rational.scalar_eq M.factors M.reps δ i.val i.property
end NormRows

open NormRows
set_option maxHeartbeats 1200000 in
theorem normRows : NormRowsStatement.{u,g,r} := by
  intro F _ _ _ _ _ G H _ _ _ _ _ _ α P E S N M A B θ _ _ C J R hR
  suffices ∃ δ : N.rows E, Lists M C J δ R by
    obtain ⟨δ, L⟩ := this
    exact ⟨δ, L.over, L.src, L.tgt, L.factor⟩
  change RepresentativeClosure (Row.push C J '' M.fixed) R at hR
  induction hR with
  | base h =>
    obtain ⟨_, ⟨δ, rfl⟩, rfl⟩ := h
    exact ⟨δ, lists_base M C J δ⟩
  | change _ _ c ih =>
    obtain ⟨δ, L⟩ := ih
    exact ⟨δ, L.change c⟩

end Langlands.Endoscopy.Classification.PrincipalCuts
