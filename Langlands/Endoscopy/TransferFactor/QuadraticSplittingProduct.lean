import Langlands.Endoscopy.LocalDuality.QuadraticCharacter
import Langlands.Endoscopy.TransferFactor.SplittingInvariant

/-! # The inversion-set product for a quadratic norm-one torus -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

namespace Langlands.Endoscopy.TransferFactor

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme LocalDuality
open scoped _root_.CategoryTheory.MonObj Classical

universe u

/-- A reduced root datum with cyclic character lattice has at most one positive root. -/
theorem eq_of_isPos_rankOne {X Y J : Type*} [Finite J] [AddCommGroup X] [AddCommGroup Y]
    (P : RootDatum J X Y) [P.IsReduced] (b : P.Base) (c : X ≃+ ℤ)
    {j k : J} (hj : b.IsPos j) (hk : b.IsPos k) : j = k := by
  have hdep : ¬ LinearIndependent ℤ ![P.root j, P.root k] := by
    intro hli
    have hle := (hli.map' c.toIntLinearEquiv.toLinearMap
      (LinearMap.ker_eq_bot.mpr c.injective)).fintype_card_le_finrank
    norm_num at hle
  rcases RootPairing.IsReduced.eq_or_eq_neg (P := P) j k hdep with he | he
  · exact P.root.injective he
  · rw [P.root_eq_neg_iff.mp he] at hj
    exact False.elim ((RootPairing.Base.IsPos.neg_iff_not b k).mp hj hk)

private theorem inversion_product {J X A : Type*} [AddCommGroup X] [CommMonoid A]
    (p : J → Prop) (β : J → X) (r : X → X) (f : J → A)
    (j : J) (hp : ∀ k, p k ↔ k = j) :
    (∏ᶠ (k : J) (_ : p k ∧ ∀ i, β i = r (β k) → ¬ p i), f k) =
      if r (β j) = β j then 1 else f j := by
  by_cases h : r (β j) = β j
  · rw [ite_eq_left h, finprod_cond_eq_prod_of_cond_iff f (t := ∅), Finset.prod_empty]
    intro k _
    simp only [Finset.notMem_empty, iff_false]
    rintro ⟨hk, hn⟩
    obtain rfl := (hp k).mp hk
    exact hn _ h.symm hk
  · rw [ite_eq_right h, finprod_cond_eq_prod_of_cond_iff f (t := {j}), Finset.prod_singleton]
    intro k _
    rw [Finset.mem_singleton]
    refine ⟨fun hk => (hp k).mp hk.1, ?_⟩
    rintro rfl
    refine ⟨(hp _).mpr rfl, fun i hi hpi => h ?_⟩
    rwa [(hp i).mp hpi, eq_comm] at hi

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Z : CommGroupScheme (Spec (CommRingCat.of F))}
  (pin : GaloisPinningData F K G)
  (e : pin.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj Z)

/-- Evaluate the coroot transported from the pinned torus at a geometric unit. -/
def transportedCorootPoint (j : pin.rootIndex) :
    Kˣ →* affinePoints Z.toGrp (CommAlgCat.of F K) :=
  WeilGm.cocharacterValue F K Z
    (CommGroupScheme.groupHom (pin.toSplitPinning.rootDatum.coroot j ≫ e.hom)) K

variable [CharZero F] [IsSepClosure F K]
  {E : Type u} [Field E] [Algebra F E] [FiniteDimensional F E]
  (h₂ : Module.finrank F E = 2) (τ : E →ₐ[F] K)
  (i : Z ≅ WeilGm.normOneCommGroupScheme (CommRingCat.of F) E)

include h₂ i in
/-- For the nontrivial coset the only factor is the positive coroot evaluated at
its own `a`-datum. The fixing subgroup gives the empty product. -/
theorem splittingTorusPart_quadratic (a : splitCharacters F K Z → Kˣ)
    (j : pin.rootIndex) (hj : pin.toSplitPinning.base.IsPos j) (σ : K ≃ₐ[F] K) :
    splittingTorusPart pin a e σ =
      if σ.symm.toAlgHom.comp τ = τ then 1
      else transportedCorootPoint pin e j (a (transportedRoot pin e j)) := by
  let c := (characterLattice.congr e).trans
    ((characterLattice.congr ((CommGroupScheme.baseChange (algebraBaseMap F K)).mapIso i)).trans
      (quadraticCharacterCoordinate F E K h₂ τ))
  let := pin.toSplitPinning.isReduced
  have hp : ∀ k, pin.toSplitPinning.base.IsPos k ↔ k = j :=
    fun k => ⟨fun hk => eq_of_isPos_rankOne _ _ c hk hj, by rintro rfl; exact hj⟩
  have hn : -(transportedRoot pin e j) ≠ transportedRoot pin e j := by
    let P := pin.toSplitPinning.rootDatum
    intro he
    have he' : -P.root j = P.root j := by
      apply (characterLattice.congr e).injective
      rw [AddEquiv.map_neg]
      exact he
    exact P.ne_neg j (P.root_eq_neg_iff.mp he'.symm)
  unfold splittingTorusPart
  rw [inversion_product _ _ _ _ j hp, quadratic_character_action_of_iso F E K h₂ τ i σ]
  by_cases h : σ.symm.toAlgHom.comp τ = τ
  · simp only [ite_eq_left h, ite_true]
  · simp only [ite_eq_right h, ite_eq_right hn, transportedCorootPoint]

end Langlands.Endoscopy.TransferFactor
