import Langlands.Stabilization.Geometric.CoefficientTransport
import Langlands.Stabilization.Geometric.CoefficientInductionProof
import Langlands.Stabilization.Geometric.ProperExpansionProof
import Langlands.Stabilization.Geometric.TestMultipliersProof
import Langlands.Stabilization.Geometric.WeylConstancyProof

/-! # Transport by induction on the auxiliary groups -/

noncomputable section

open Langlands.Global
open scoped Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F]

namespace GeometricSetting.Transport

variable {A B : GeometricSetting F} (X : Transport A B)

private theorem coord (p : A.ζ.Part A.V) (d : A.D.delta p) (z : B.D.U (X.part p)) :
    (A.D.B p).repr (X.pull p z) d =
      (X.scale ⟨p,d⟩ : ℂ) * (B.D.B (X.part p)).repr z (X.index p d) := by
  have eq : ((A.D.B p).coord d).comp (X.pull p) =
      (X.scale ⟨p,d⟩ : ℂ) • (B.D.B (X.part p)).coord (X.index p d) := by
    apply (B.D.B (X.part p)).ext
    intro y
    obtain ⟨x, rfl⟩ := (X.index p).surjective y
    by_cases hx : x = d
    · subst x
      simp [X.basis, Module.Basis.coord_apply]
    · simp [X.basis, Module.Basis.coord_apply, Ne.symm hx]
  exact DFunLike.congr_fun eq z

private def stableEquiv : ↥A.D.Δ ≃ ↥B.D.Δ :=
  (Equiv.sigmaCongr X.part X.index).subtypeEquiv X.stable

private theorem stable_eval (d : ↥A.D.Δ) (g : A.T.space) (h : B.T.space)
    (he : h - X.test g ∈ B.D.stablyNull) :
    B.D.endoscopic (X.stableEquiv d).val h =
      (X.scale d.val : ℂ) * A.D.endoscopic d.val g := by
  have hz := (X.stableEquiv d).property he
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at hz
  rw [hz]
  obtain ⟨⟨p,x⟩, _⟩ := d
  change (B.D.B (X.part p) (X.index p x)).val (X.test g) = _
  rw [← X.eval, X.basis]
  rfl

private theorem separate (N : A.D.NormalizedTests) (d : A.D.Blocks) (e : B.D.Blocks)
    (hd : A.D.FiniteOnSupports d) (he : B.D.FiniteOnSupports e)
    (eq : ∀ f, A.D.blockSum d f = B.D.blockSum e (X.test f)) :
    ∀ p, d p = X.pull p (e (X.part p)) := by
  let t : A.D.Blocks := fun p => X.pull p (e (X.part p))
  have ht : A.D.FiniteOnSupports t := by
    intro Y hY
    apply (X.finite _ he Y hY).subset
    rintro p ⟨hp, hv⟩
    exact ⟨fun hz => hp (by change e (X.part p) = 0 at hz; simp [t, hz]), hv⟩
  have hf : A.D.FiniteOnSupports (d - t) := by
    intro Y hY
    apply ((hd Y hY).union (ht Y hY)).subset
    rintro p ⟨hp, hv⟩
    by_cases h : d p = 0
    · exact Or.inr ⟨fun hz => hp (by simp [h, hz]), hv⟩
    · exact Or.inl ⟨h, hv⟩
  obtain ⟨_, n, M, hs, ho⟩ := N
  have hv := (testMultipliers F _ _ _ _ _ A.D n M hs ho).1
  have sep := ((localization A.D).2.2 (A.ζ.weylConstant A.V)).2.2 .orbital hv (d - t) hf
  have hz : ∀ f, A.D.blockSum (d - t) f = 0 := by
    intro f
    have ht' : A.D.blockSum t f = B.D.blockSum e (X.test f) := by
      simp only [DistributionBasis.blockSum, t, X.eval]
      exact finsum_comp_equiv X.part (f := fun p => (e p).val (X.test f))
    have diff : A.D.blockSum (d - t) f = A.D.blockSum d f - A.D.blockSum t f :=
      finsum_sub_distrib ((localization A.D).2.1 d hd f).1 ((localization A.D).2.1 t ht f).1
    rw [diff, ht', eq f, sub_self]
  exact fun p => sub_eq_zero.mp (sep.1.mp (fun f _ => hz f) p trivial)

private theorem agrees_of_proper (C : CoefficientFamilies.{u,v,w,r} A.D)
    (E : CoefficientFamilies.{u,v,w,r} B.D)
    (inv : ∀ k p, C.invariantBlocks k p = X.pull p (E.invariantBlocks k (X.part p)))
    (proper : ∀ k p, C.properSum k p = X.pull p (E.properSum k (X.part p))) :
    X.Agrees C E := by
  intro k p
  have hi := inv k p
  unfold CoefficientFamilies.invariantBlocks at hi
  refine ⟨proper k p, ?_, ?_⟩
  · intro d
    unfold CoefficientFamilies.residualCoordinates CoefficientFibre.stableCoeff
      CoefficientFibre.residual
    rw [hi, proper, ← map_sub, X.coord]
  · simp only [CoefficientFamilies.endoscopicCoordinates, CoefficientFibre.endoscopicCoeff,
      CoefficientFamilies.residualCoordinates, CoefficientFibre.stableCoeff,
      CoefficientFibre.residual, LinearEquiv.symm_apply_apply]
    by_cases h : A.G.toMultipleGroup.IsQuasiSplit
    · simp [h, X.quasi.mp h, hi, proper]
    · simp [h, mt X.quasi.mpr h, proper]

end GeometricSetting.Transport

namespace CoefficientSystem

variable {S T : CoefficientSystem.{u,v,w,r} F} {b : ∀ i, S.Lower i} {c : ∀ j, T.Lower j}
    {i : ↥S.settings} {j : ↥T.settings} {a : (S.transfers i).reps.Index}
    {a' : (T.transfers j).reps.Index}

private theorem lower_change (hb : S.IsSolution b) (hc : T.IsSolution c)
    (Y : GeometricSetting.Transport (S.next i a).val (T.next j a').val)
    (ih : Y.Agrees (S.families (S.next i a) (b (S.next i a)))
      (T.families (T.next j a') (c (T.next j a'))))
    (k : GeometricRange) (d : ↥(S.next i a).val.D.Δ) :
    (S.families i (b i)).lower k ⟨a,d⟩ =
      (Y.scale d.val : ℂ) * (T.families j (c j)).lower k ⟨a',Y.stableEquiv d⟩ := by
  have h₁ := (hb i a d).2
  have h₂ := (hc j a' (Y.stableEquiv d)).2
  have ht := (ih k d.val.1).2.1 d.val.2
  cases k with
  | orbital => exact h₁.1.trans (ht.trans (congrArg ((Y.scale d.val : ℂ) * ·) h₂.1.symm))
  | elliptic =>
    refine h₁.2.trans (Eq.trans ?_ (congrArg ((Y.scale d.val : ℂ) * ·) h₂.2.symm))
    have ha : ((S.transfers i).aux a).basis.admissibleΔE d.val ↔
        ((T.transfers j).aux a').basis.admissibleΔE (Y.stableEquiv d).val := Y.admissible d.val
    by_cases h : ((S.transfers i).aux a).basis.admissibleΔE d.val
    · erw [ite_eq_left h, ite_eq_left (ha.mp h)]
      exact ht
    · erw [ite_eq_right h, ite_eq_right (mt ha.mpr h), mul_zero]

private theorem lower_form_change (hb : S.IsSolution b) (hc : T.IsSolution c)
    (Y : GeometricSetting.Transport (S.next i a).val (T.next j a').val)
    (ih : Y.Agrees (S.families (S.next i a) (b (S.next i a)))
      (T.families (T.next j a') (c (T.next j a'))))
    (k : GeometricRange) (g : (S.next i a).val.T.space) (h : (T.next j a').val.T.space)
    (he : h - Y.test g ∈ (T.next j a').val.D.stablyNull) :
    (S.families i (b i)).lowerForm k a g = (T.families j (c j)).lowerForm k a' h := by
  refine Eq.trans ?_ (finsum_comp_equiv Y.stableEquiv
    (f := fun d => (T.families j (c j)).lowerTerm k a' h d))
  apply finsum_congr
  intro d
  change (S.families i (b i)).lower k ⟨a,d⟩ * (S.next i a).val.D.endoscopic d.val g =
    (T.families j (c j)).lower k ⟨a',Y.stableEquiv d⟩ *
      (T.next j a').val.D.endoscopic (Y.stableEquiv d).val h
  erw [lower_change hb hc Y ih k d, Y.stable_eval d g h he, mul_assoc, mul_left_comm]

private theorem proper_change (hb : S.IsSolution b) (hc : T.IsSolution c)
    (N : i.val.D.NormalizedTests)
    (ms : (S.transfers i).Matches) (mt : (T.transfers j).Matches)
    (hs : S.Supported i (b i)) (ht : T.Supported j (c j))
    {R : S.Comparisons T} (H : S.CompatibleChoices T R)
    {X : GeometricSetting.Transport i.val j.val} (hx : R i j X)
    (ih : ∀ a a' Y, R (S.next i a) (T.next j a') Y →
      Y.Agrees (S.families (S.next i a) (b (S.next i a)))
        (T.families (T.next j a') (c (T.next j a')))) :
    X.Agrees (S.families i (b i)) (T.families j (c j)) := by
  obtain ⟨inv, e, hh⟩ := H i j X hx
  refine X.agrees_of_proper _ _ inv fun k => ?_
  have h₁ := (hs.2 k).1
  have h₂ := (ht.2 k).1
  have p₁ := (properExpansion _ k h₁.2.1 h₁.2.2).2
  have p₂ := (properExpansion _ k h₂.2.1 h₂.2.2).2
  apply X.separate N _ _ p₁.1 p₂.1
  intro f
  have one (x) : ∃ (g : ((S.transfers i).aux x).tests.space)
      (h : ((T.transfers j).aux (e x)).tests.space),
      ((S.transfers i).aux x).Match f g ∧ ((T.transfers j).aux (e x)).Match (X.test f) h ∧
        (S.families i (b i)).lowerForm k x g = (T.families j (c j)).lowerForm k (e x) h := by
    obtain ⟨Y, hy, hh'⟩ := (hh x).2
    obtain ⟨g, h, mg, mh, he⟩ := hh' f
    exact ⟨g, h, mg, mh, lower_form_change hb hc Y (ih _ _ _ hy) k g h he⟩
  choose g h mg mh me using one
  obtain ⟨t, he⟩ := (Equiv.piCongrLeft (fun y => ((T.transfers j).aux y).tests.space)
    e).symm.surjective h
  have he' : ∀ x, t (e x) = h x := fun x => congrFun he x
  have mm : ∀ y, ((T.transfers j).aux y).Match (X.test f) (t y) := by
    intro y
    obtain ⟨x, rfl⟩ := e.surjective y
    rw [he']
    exact mh x
  erw [p₁.2.2 ms f g mg, p₂.2.2 mt (X.test f) t mm, ← finsum_comp_equiv e]
  apply finsum_congr
  intro x
  erw [he' x, me x, (hh x).1]
  rfl

end CoefficientSystem

theorem coefficientTransport : CoefficientTransportStatement.{u,v,w,r} := by
  intro F _ _ S T hs ht N ms mt R H b c hb hc
  have ss := ((coefficientInduction S).2 hs).2 b hb
  have st := ((coefficientInduction T).2 ht).2 c hc
  have main : ∀ i j X, R i j X → X.Agrees (S.families i (b i)) (T.families j (c j)) := by
    intro i
    apply (measure fun z : ↥S.settings => z.val.G.inductionRank).wf.induction i
    intro z ih j X hx
    apply CoefficientSystem.proper_change hb hc (N z) (ms z) (mt j) (ss.1 z) (st.1 j) H hx
    exact fun a a' => ih (S.next z a) ((coefficientInduction S).1 z a) (T.next j a')
  refine ⟨main, ?_⟩
  intro A h l hx k p
  have hv := (main _ _ _ hx k p).2
  refine ⟨(A.D.A p).repr.symm.injective hv.2, ?_⟩
  ext d
  exact (hv.1 d).trans (one_mul _)

end Langlands.Stabilization.Geometric
