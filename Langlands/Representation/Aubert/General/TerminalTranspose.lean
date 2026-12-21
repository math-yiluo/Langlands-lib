import Langlands.Representation.Aubert.General.DegreeTranspose
import Langlands.Representation.Aubert.General.Naturality

/-! # Transposition through the signed differential and the terminal quotient -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000
open CategoryTheory MeasureTheory
universe uI uG uV

namespace Langlands.Aubert.CutComplex.Diagram
variable {ι : Type uI} [LinearOrder ι] [Fintype ι] (D E : Diagram.{uI,uV} ι)

/-- To compare two linear forms on differentials of single vectors, compare them
on the images under each inclusion of cut sets. -/
theorem agree_differential_single {k : ℕ} (s : {s : Finset ι // s.card = k})
    (x : D.Obj s.1) (y : E.Obj s.1) (L : D.Degree (k+1) →ₗ[ℂ] ℂ)
    (R : E.Degree (k+1) →ₗ[ℂ] ℂ)
    (he : ∀ (t : {t : Finset ι // t.card = k+1}) (hst : s.1 ⊆ t.1),
      L (Pi.single t (D.map hst x)) = R (Pi.single t (E.map hst y))) :
    L (D.degreeDifferential k (Pi.single s x)) = R (E.degreeDifferential k (Pi.single s y)) := by
  rw [← Finset.univ_sum_single (D.degreeDifferential k _),
    ← Finset.univ_sum_single (E.degreeDifferential k _), map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro t _
  let l := L.comp (LinearMap.single ℂ _ t)
  let r := R.comp (LinearMap.single ℂ _ t)
  change l (D.differential (D.extend k (Pi.single s x)) t.1) =
    r (E.differential (E.extend k (Pi.single s y)) t.1)
  simp only [differential_apply, Finset.sum_apply, map_sum]
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i ∈ t.1
  · have hc : (t.1.erase i).card = k := Nat.succ.inj ((Finset.card_erase_add_one hi).trans t.2)
    simp only [step_apply, hi, ↓reduceIte, map_smul, extend_apply, hc, ↓reduceDIte]
    by_cases hs : (⟨t.1.erase i, hc⟩ : {s : Finset ι // s.card = k}) = s
    · subst s
      simp only [Pi.single_eq_same]
      exact congrArg (fun z : ℂ => sign t.1 i • z) (he t (Finset.erase_subset i t.1))
    · simp only [Pi.single_eq_of_ne hs, map_zero]
  · simp only [step_apply, hi, ↓reduceIte, map_zero]

end Langlands.Aubert.CutComplex.Diagram

namespace Langlands.Aubert.General.Complex
open SmoothRep Induction

variable {ι : Type uI} [LinearOrder ι] [Fintype ι]
variable {G : Type uG} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G]
variable (P M U : Finset ι → Subgroup G)
variable (h : ∀ s, IsSemidirectDecomposition (P s) (M s) (U s))
variable (hc : ∀ s, IsClosed (U s : Set G))
variable (hδ : ∀ s, IsUnimodularModulus (U s) (hc s))
variable (hP : Antitone P) (hU : Monotone U)
variable [∀ s, CompactSpace (LeftQuotient (P s))]
variable {A B Z : SmoothRep.{0,uG,max uI uG uV} ℂ G} {k : ℕ}

/-- The same exterior signs occur on the two sides of a transposed pairing. -/
theorem IsDegreeTranspose.differential
    {f : degreeObject.{uI,uG,max uI uV} P M U h hc A (k+1) ⟶ B.contragredient}
    {g : degreeObject.{uI,uG,max uI uV} P M U h hc B (k+1) ⟶ A.contragredient}
    (e : IsDegreeTranspose.{uI,uG,uV} P M U h hc hδ f g) :
    IsDegreeTranspose.{uI,uG,uV} P M U h hc hδ
      (degreeMorphism.{uI,uG,max uI uV} P M U h hc hδ hP hU A k ≫ f)
      (degreeMorphism.{uI,uG,max uI uV} P M U h hc hδ hP hU B k ≫ g) := by
  intro s C x y
  refine CutComplex.Diagram.agree_differential_single
    (diagram.{uI,uG,max uI uV} P M U h hc hδ hP hU A)
    (diagram.{uI,uG,max uI uV} P M U h hc hδ hP hU B) s
    (orbitSection.{uG,max uI uV} (h s.1) (hc s.1) (hδ s.1) A C x)
    (orbitSection.{uG,max uI uV} (h s.1) (hc s.1) (hδ s.1) B C y)
    (smoothDualPairing _ (hom (reverseForm f) y))
    (smoothDualPairing _ (hom (reverseForm g) x)) ?_
  intro t hst
  have ex := transition_orbitSection.{uG,max uI uV,uI} P M U h hc hδ hP hU A hst C x
  have ey := transition_orbitSection.{uG,max uI uV,uI} P M U h hc hδ hP hU B hst C y
  erw [ex, ey]
  exact e t (Region.pull (hP hst) C) x y

/-- If the first form descends, its transpose kills the incoming boundaries as well. -/
theorem transpose_kills_boundary
    (f : (terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).obj A ⟶ B.contragredient)
    (g : degreeObject.{uI,uG,max uI uV} P M U h hc B k ⟶ A.contragredient)
    (e : IsDegreeTranspose.{uI,uG,uV} P M U h hc hδ
      ((terminalProjectionNat.{uI,uG,max uI uV} P M U h hc hδ hP hU k).app A ≫ f) g) :
    boundary.{uI,uG,max uI uV} P M U h hc hδ hP hU B k ≤ LinearMap.ker (hom g).toLinearMap := by
  cases k with
  | zero => exact bot_le
  | succ k =>
    have ha : degreeMorphism.{uI,uG,max uI uV} P M U h hc hδ hP hU A k ≫
        (terminalProjectionNat.{uI,uG,max uI uV} P M U h hc hδ hP hU (k+1)).app A = 0 := by
      apply hom_ext'
      exact terminalProjection_comp_differential P M U h hc hδ hP hU A k
    have hd := IsDegreeTranspose.differential P M U h hc hδ hP hU e
    erw [← Category.assoc, ha, Limits.zero_comp] at hd
    have hz : degreeMorphism.{uI,uG,max uI uV} P M U h hc hδ hP hU B k ≫ g = 0 := by
      apply degree_form_ext P M U h hc hδ
      intro s C y x
      erw [← hd s C x y, Limits.comp_zero, Limits.comp_zero]
      rfl
    rintro _ ⟨v, rfl⟩
    exact congrArg (fun t => hom t v) hz

omit [∀ s, CompactSpace (LeftQuotient (P s))] in
/-- Factor a map killing the boundaries through the actual equivariant quotient. -/
theorem exists_terminal_desc (g : degreeObject.{uI,uG,max uI uV} P M U h hc B k ⟶ Z)
    (hg : boundary.{uI,uG,max uI uV} P M U h hc hδ hP hU B k ≤ LinearMap.ker (hom g).toLinearMap) :
    ∃ t : (terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).obj B ⟶ Z,
      (terminalProjectionNat.{uI,uG,max uI uV} P M U h hc hδ hP hU k).app B ≫ t = g := by
  refine ⟨ofHom {
    toLinearMap := (boundary P M U h hc hδ hP hU B k).liftQ (hom g).toLinearMap hg
    isIntertwining' := ?_ }, rfl⟩
  intro a
  apply LinearMap.ext
  intro v
  obtain ⟨w, rfl⟩ := terminalProjection_surjective P M U h hc hδ hP hU B k v
  exact LinearMap.congr_fun ((hom g).isIntertwining' a) w

/-- Pairings on terminal quotients are transposed when their pullbacks are. -/
def IsTerminalTranspose
    (f : (terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).obj A ⟶ B.contragredient)
    (g : (terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).obj B ⟶ A.contragredient) : Prop :=
  IsDegreeTranspose.{uI,uG,uV} P M U h hc hδ
    ((terminalProjectionNat.{uI,uG,max uI uV} P M U h hc hδ hP hU k).app A ≫ f)
    ((terminalProjectionNat.{uI,uG,max uI uV} P M U h hc hδ hP hU k).app B ≫ g)

theorem IsTerminalTranspose.unique
    {f : (terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).obj A ⟶ B.contragredient}
    {g g' : (terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).obj B ⟶ A.contragredient}
    (e : IsTerminalTranspose P M U h hc hδ hP hU f g)
    (e' : IsTerminalTranspose P M U h hc hδ hP hU f g') : g = g' := by
  have : Epi ((terminalProjectionNat.{uI,uG,max uI uV} P M U h hc hδ hP hU k).app B) :=
    (SmoothRep.epi_iff_surjective _).mpr
      (terminalProjection_surjective P M U h hc hδ hP hU B k)
  apply (cancel_epi ((terminalProjectionNat.{uI,uG,max uI uV} P M U h hc hδ hP hU k).app B)).mp
  apply degree_form_ext P M U h hc hδ
  intro s C y x
  exact (e s C x y).symm.trans (e' s C x y)

variable [MeasurableSpace G] (hd : ∀ s, ∃ μ : Measure (⊤ : Subgroup G),
  ∃ E, IsNaturalIntegralDuality.{uG,max uI uG uV} (h s) (hc s) ⊤ μ E)

include hd in
theorem exists_terminalTranspose
    (f : (terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).obj A ⟶ B.contragredient) :
    ∃ g, IsTerminalTranspose P M U h hc hδ hP hU f g := by
  obtain ⟨g, e⟩ := exists_degreeTranspose P M U h hc hδ hd
    ((terminalProjectionNat.{uI,uG,max uI uV} P M U h hc hδ hP hU k).app A ≫ f)
  obtain ⟨g', hg'⟩ := exists_terminal_desc P M U h hc hδ hP hU g
    (transpose_kills_boundary P M U h hc hδ hP hU f g e)
  refine ⟨g', ?_⟩
  unfold IsTerminalTranspose
  erw [hg']
  exact e

/-- Transpose invariant bilinear forms across the terminal cokernel functor. -/
def terminalTranspose (k : ℕ) :
    ((terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).obj A ⟶ B.contragredient) ≃
      ((terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).obj B ⟶ A.contragredient) where
  toFun f := (exists_terminalTranspose P M U h hc hδ hP hU hd f).choose
  invFun g := (exists_terminalTranspose P M U h hc hδ hP hU hd g).choose
  left_inv f := IsTerminalTranspose.unique P M U h hc hδ hP hU
    (exists_terminalTranspose P M U h hc hδ hP hU hd _).choose_spec
    (IsDegreeTranspose.symm P M U h hc hδ
      (exists_terminalTranspose P M U h hc hδ hP hU hd f).choose_spec)
  right_inv g := IsTerminalTranspose.unique P M U h hc hδ hP hU
    (exists_terminalTranspose P M U h hc hδ hP hU hd _).choose_spec
    (IsDegreeTranspose.symm P M U h hc hδ
      (exists_terminalTranspose P M U h hc hδ hP hU hd g).choose_spec)

theorem terminalTranspose_spec
    (f : (terminalFunctor.{uI,uG,max uI uV} P M U h hc hδ hP hU k).obj A ⟶ B.contragredient) :
    IsTerminalTranspose P M U h hc hδ hP hU f (terminalTranspose P M U h hc hδ hP hU hd k f) :=
  (exists_terminalTranspose P M U h hc hδ hP hU hd f).choose_spec

end Langlands.Aubert.General.Complex
