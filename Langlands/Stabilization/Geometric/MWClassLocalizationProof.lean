import Langlands.Stabilization.Geometric.MWClassLocalization

/-! # Localized evaluations and regular matching -/

noncomputable section

open Langlands.Global Langlands.Endoscopy.Global Langlands.RestrictedTensor
open scoped Classical

universe u

namespace Langlands.Stabilization

open Langlands.Stabilization.Geometric GeometricRange Descent.GeometricCoefficients

private theorem cut_match {ι : Type} {A B : OrbitalFamily.{0,0,0} ι} {M : MatchingFamily A B}
    {U : Finset ι} {x x' : A.At U} {y y' : B.At U}
    (h : M.MatchesAt U x y) (r : RealizedTransfer.SameMultiplier M U x x' y y') :
    M.MatchesAt U x' y' := by
  intro j
  obtain ⟨a, ha, hb⟩ := r j
  rw [ha, hb, h j]

private theorem unit_lift {F : Type} [Field F] [NumberField F] {V W : Finset (Place F)}
    {G : GlobalKGroup F} {Z : GlobalCentralTorus G} {ζ : Z.Character}
    {T : GeometricTests ζ W} {D : DistributionBasis ζ W T}
    {E : AuxiliaryTransfer D} {s t : T.space} {g k : E.tests.space} (h : V = W)
    (H : E.CutRows s t g k) : AuxiliaryTransfer.UnitLift h.subset E t k := by
  subst V
  cases H with
  | realized R e h =>
    obtain ⟨x, x', y, y', _, ht, _, hk, m, q⟩ := h
    apply AuxiliaryTransfer.UnitLift.old R e
    refine ⟨x', y', 0, 0, cut_match m q, fun i hi hn => (hn hi).elim, ?_, ?_⟩
    · simpa only [transition_self, LinearMap.id_apply] using ht
    · simpa only [transition_self, LinearMap.id_apply] using hk

/-- Summing the expansions for all labels gives the evaluation after cutoff. -/
private theorem regroup {C I : Type} [Fintype C] [DecidableEq C] {J : I → Type}
    (P : Finset I) (rows : ∀ p, Finset (J p)) (tag : ∀ p, J p → Option C)
    (a b t : ∀ p, J p → ℂ)
    (ht : ∀ p ∈ P, ∀ x ∈ rows p, t p x = if tag p x = none then 0 else b p x) :
    (∑ c : C, ∑ p ∈ P, ∑ x ∈ rows p, if tag p x = some c then a p x * b p x else 0) =
      ∑ p ∈ P, ∑ x ∈ rows p, a p x * t p x := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p hp => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [ht p hp x hx]
  cases tag p x <;> simp

private theorem eval_block {F : Type} [Field F] [NumberField F]
    (A : CoefficientCase.{0,0,0,0} F) (p : A.ζ.Part A.V) (t : A.T.space) :
    (A.C.invariantBlocks orbital p).val t =
      ∑ γ ∈ (A.C.invariant orbital p).support,
        A.C.invariant orbital p γ * (A.D.A p γ).val t := by
  have h := (A.D.A p).linearCombination_repr (A.C.invariantBlocks orbital p)
  rw [show (A.D.A p).repr (A.C.invariantBlocks orbital p) = A.C.invariant orbital p from
    (A.D.A p).repr.apply_symm_apply _, Finsupp.linearCombination_apply, Finsupp.sum] at h
  rw [← h]
  simp only [Submodule.coe_sum, SetLike.val_smul, LinearMap.sum_apply,
    LinearMap.smul_apply, smul_eq_mul]

namespace Descent.GeometricCoefficients.System.ClassLocalization

private theorem union_eval {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {A B : Input F V} {D : A.X.Datum} (e : Term A B D) (d : B.Class → B.ordinary.Q →ₗ[ℂ] ℂ)
    (O : A.Class) (g : B.ordinary.Q) :
    letI := (e.finite O).fintype
    e.unionSum d O g = ∑ c : ↥(StableCorrespondence.endoscopicClasses e.charts O), d c.val g := by
  simp only [Term.unionSum, LinearMap.sum_apply]

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {S : System.{u} F V} {i : S.Inner} {O : (S.input i.val).Class}
    {A : CoefficientCase.{0,0,0,0} F} {P : Finset (A.ζ.Part A.V)}
    {raw : (S.input i.val).ordinary.Q → A.T.space} {cut : A.T.space → A.T.space}
    (H : S.ClassLocalization i O A P raw cut)

include H in
private theorem restrict (f : (S.input i.val).ordinary.Q) :
    Nonempty (S.RestrictionFromUnits i O A P f (cut (raw f))) := by
  refine ⟨{
    sub := H.level.subset
    invariant := ?_
    σ := H.σ.toEmbedding
    weight := H.weight
    extend := fun j => (H.localize j).comp (H.original j)
    lower := ?_
    old := fun j => unit_lift H.level (H.regular j f)
    newDatum := fun e he => (he (H.σ.surjective e)).elim }⟩
  · let := ((S.input i.val).finite O).fintype
    simp only [Input.invariant, LinearMap.sum_apply, H.rational, eval_block]
    exact regroup P (fun p => (A.C.invariant orbital p).support)
      (fun p γ => H.label (A.D.semisimple ⟨p, γ⟩)) (fun p γ => A.C.invariant orbital p γ)
      (fun p γ => (A.D.A p γ).val (raw f)) (fun p γ => (A.D.A p γ).val (cut (raw f)))
      (H.retain f)
  · intro j g
    let := (((S.family i.val).term j).finite O).fintype
    refine (union_eval ((S.family i.val).term j) (S.SA (S.child i.val j)) O g).trans ?_
    refine (Finset.sum_congr rfl (fun c _ => H.childExpansion j c g)).trans ?_
    exact regroup P (fun p => (A.C.lowerFibre orbital p).support)
      (fun _ x => H.lowerLabel j x.val.1) (fun p x => A.C.lowerFibre orbital p x)
      (fun _ x => A.auxiliaryAt (H.σ j) (H.original j g) x.val.1)
      (fun _ x => A.auxiliaryAt (H.σ j) (H.localize j (H.original j g)) x.val.1)
      (H.lowerRetain j g)

end Descent.GeometricCoefficients.System.ClassLocalization

/-- The two localizations give restrictions on the same cutoff test. -/
theorem mwClassLocalization : MWClassLocalizationStatement.{u} := by
  intro F _ _ V S i j O R _ G Z ζ T D₁ D₂ C₁ C₂ P a b cut A B same X Y f g h
  refine ⟨cut (a f), X.restrict f, ?_⟩
  rw [same f g h]
  exact Y.restrict g

end Langlands.Stabilization
