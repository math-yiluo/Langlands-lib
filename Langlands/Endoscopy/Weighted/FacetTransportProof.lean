import Langlands.Endoscopy.Weighted.PinnedSideTransport
import Langlands.Endoscopy.Weighted.PinnedWordSign
import Langlands.Endoscopy.Weighted.FacetUnramified
import Langlands.Endoscopy.Weighted.LocalModelWeyl
import Langlands.Endoscopy.Weighted.JointAction
import Langlands.Endoscopy.Weighted.FacetWordIntegrality

/-! # A common transport for matched word expansions -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open scoped CategoryTheory.MonObj GeometricLie

universe i x y r u v

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

attribute [local instance] affineBaseChange

section Coordinates

variable {D : BasedDatum.{i,x,y}} {S : Set D.I} {k₁ : Type u} {k₂ : Type v} [Field k₁] [Field k₂]
  {G₁ : GroupScheme (Spec (CommRingCat.of k₁))} [IsAffineHom G₁.X.hom]
  {G₂ : GroupScheme (Spec (CommRingCat.of k₂))} [IsAffineHom G₂.X.hom]
  {p₁ : SplitPinning G₁} {p₂ : SplitPinning G₂}

theorem symm_simpleWord_cons (L : LeviCoordinates p₁ D S) (a : p₁.base.support)
    (l : List p₁.base.support) (ψ : D.X) :
    L.weight.symm (simpleWord p₁ (a :: l) • L.weight ψ) =
      D.datum.reflection (L.index a) (L.weight.symm (simpleWord p₁ l • L.weight ψ)) := by
  have h : simpleWord p₁ (a :: l) =
      RootPairing.weylGroup.ofIdx p₁.rootDatum a.val * simpleWord p₁ l := by
    simp only [simpleWord, List.map_cons, List.prod_cons]
  rw [h, mul_smul, RootPairing.weylGroup.ofIdx_smul, RootPairing.Equiv.reflection_smul]
  obtain ⟨y, hy⟩ := L.weight.surjective (simpleWord p₁ l • L.weight ψ)
  rw [← hy, ← L.reflection, LeviCoordinates.conjugate_apply]
  simp only [LinearEquiv.symm_apply_apply]

/-- Two coordinate systems with matching simple indices carry corresponding simple words
to the same automorphism of the common character lattice. -/
theorem simpleWord_transport (L₁ : LeviCoordinates p₁ D S) (L₂ : LeviCoordinates p₂ D S)
    (b : p₁.base.support ≃ p₂.base.support) (hi : ∀ a, L₁.index a.val = L₂.index (b a).val)
    (l : List p₁.base.support) (ψ : D.X) :
    L₁.weight.symm (simpleWord p₁ l • L₁.weight ψ) =
      L₂.weight.symm (simpleWord p₂ (l.map b) • L₂.weight ψ) := by
  induction l with
  | nil => simp [simpleWord]
  | cons a l ih => rw [List.map_cons, symm_simpleWord_cons, symm_simpleWord_cons, ih, hi a]

/-- Matching simple indices give matching Cartan integers. -/
theorem pairing_transport (L₁ : LeviCoordinates p₁ D S) (L₂ : LeviCoordinates p₂ D S)
    (b : p₁.base.support ≃ p₂.base.support) (hi : ∀ a, L₁.index a.val = L₂.index (b a).val)
    (i j : p₁.base.support) :
    p₁.rootDatum.pairing i j = p₂.rootDatum.pairing (b i) (b j) := by
  rw [← RootPairing.root_coroot_eq_pairing, ← RootPairing.root_coroot_eq_pairing, ← L₁.root,
    ← L₂.root, L₁.pairing, L₂.pairing, hi i, hi j]

end Coordinates

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {F' : Type v} [Field F'] [ValuativeRel F'] [TopologicalSpace F']
  [IsNonarchimedeanLocalField F'] {A' : FieldFrame k F'} {B' : TameFrame A'} {Q : TameGrading B'}

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure F'
local notation "extG" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) G
local notation "extG'" G => Functor.obj (GroupScheme.baseChange (algebraBaseMap F' K')) G

/-- A natural number vanishing in the local field is divisible by the residue
characteristic. -/
theorem ringChar_dvd_of_natCast (A : FieldFrame k F) {n : ℕ} (h : (n : F) = 0) :
    ringChar k ∣ n := by
  have h1 : (n : FML.ringOfIntegers F) = 0 := Subtype.ext (by push_cast; exact h)
  have h2 : (n : k) = 0 := by
    rw [← map_natCast A.residue, ← map_natCast (IsLocalRing.residue (FML.ringOfIntegers F)),
      h1, map_zero, map_zero]
  exact (ringChar.spec k n).mp h2

/-- Under the Waldspurger bound, the order of the Weyl group of a pinning in
Levi coordinates is invertible in the separable closure. -/
theorem weyl_isUnit_of_good (A : FieldFrame k F) {M : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom M.X.hom] {q : SplitPinning M} (L : LeviCoordinates q D R) {N : ℕ}
    (hp : WaldspurgerGood N (ringChar k)) (hr : Module.finrank ℤ D.X ≤ N) :
    IsUnit (Nat.card q.rootDatum.weylGroup : K) := by
  let := Ngo.finite_weylGroup D.datum
  have hn : ¬ ringChar k ∣ Nat.card D.datum.weylGroup :=
    not_dvd_card_of_lattice hp.1 ((Nat.add_le_add_right hr 2).trans hp.2.1)
      ((RootPairing.Equiv.weightHom D.datum).comp D.datum.weylGroup.subtype)
      ((RootPairing.Equiv.weightHom_injective D.datum).comp Subtype.val_injective)
  refine isUnit_iff_ne_zero.mpr fun h => hn (dvd_trans (ringChar_dvd_of_natCast A ?_) L.weyl_dvd)
  apply (algebraMap F K).injective
  rw [map_natCast, map_zero]
  exact h

/-- Two Galois elements realizing the same tame operator differ by an element fixing the
tame field. -/
theorem mem_fixing_of_realizedBy {τ : TameOperator k} {σ σ₀ : Gal(K/F)}
    (hσ : τ.RealizedBy B σ) (hσ₀ : τ.RealizedBy B σ₀) :
    σ₀⁻¹ * σ ∈ B.tameField.fixingSubgroup := by
  obtain ⟨s, hs, es⟩ := hσ
  obtain ⟨s₀, hs₀, es₀⟩ := hσ₀
  have hs' : s = s₀ := B.realizes_unique τ hs hs₀
  rw [IntermediateField.mem_fixingSubgroup_iff]
  intro z hz
  have h1 : σ z = (s ⟨z, hz⟩).val := es ⟨z, hz⟩
  have h2 : σ₀ z = (s₀ ⟨z, hz⟩).val := es₀ ⟨z, hz⟩
  rw [AlgEquiv.mul_apply, h1, hs', ← h2, ← AlgEquiv.mul_apply, inv_mul_cancel,
    AlgEquiv.one_apply]

theorem smul_eq_of_realizedBy (C : PinnedData R P)
    (hg : ∀ ρ ∈ B.tameField.fixingSubgroup, ρ • C.g = C.g) {τ : TameOperator k}
    {σ σ₀ : Gal(K/F)} (hσ : τ.RealizedBy B σ) (hσ₀ : τ.RealizedBy B σ₀) :
    σ • C.g = σ₀ • C.g :=
  calc σ • C.g = σ₀ • ((σ₀⁻¹ * σ) • C.g) := by rw [smul_smul, mul_inv_cancel_left]
    _ = σ₀ • C.g := by rw [hg _ (mem_fixing_of_realizedBy hσ hσ₀)]

/-- The elements fixing the tame field realize one common tame operator. -/
theorem exists_operator_of_fixes (B : TameFrame A) :
    ∃ τ₀ : TameOperator k, ∀ σ : Gal(K/F), (∀ z : B.tameField, σ z.val = z.val) →
      τ₀.RealizedBy B σ := by
  obtain ⟨τ₀, h, -⟩ := B.existsUnique_operator 1
  exact ⟨τ₀, fun σ hσ => ⟨1, h, fun z => hσ z⟩⟩

/-- A nonzero tame value with the same graded term as a second one, multiplied by a sign,
gives multipliers in one common graded piece with one common nonzero residue. -/
theorem exists_graded_pair {x : B.tameField} {y : B'.tameField} (hx : x ≠ 0)
    (hxy : SameGradedTerm P.graded Q.graded x y) (ε : ℤˣ) :
    ∃ (s : ℚ) (u : (AlgebraicClosure k)ˣ) (c : P.graded.piece s) (c' : Q.graded.piece s),
      P.graded.reduce s c = u ∧ Q.graded.reduce s c' = u ∧
        c.val.val = x.val * ((ε : ℤ) : K) ∧ c'.val.val = y.val * ((ε : ℤ) : K') := by
  have hv : P.graded.val x ≠ ⊤ := fun h => hx ((AddValuation.top_iff _).mp h)
  obtain ⟨s, hs⟩ : ∃ s : ℚ, P.graded.val x = s := ⟨_, (WithTop.coe_untop _ hv).symm⟩
  have hs' : Q.graded.val y = s := hxy.1.symm.trans hs
  have mx : x ∈ P.graded.piece s := (P.graded.mem_piece s x).mpr hs.ge
  have my : y ∈ Q.graded.piece s := (Q.graded.mem_piece s y).mpr hs'.ge
  have hne : P.graded.reduce s ⟨x, mx⟩ ≠ 0 := fun h =>
    lt_irrefl _ (lt_of_lt_of_eq ((P.graded.ker_reduce s ⟨x, mx⟩).mp h) hs)
  rcases Int.units_eq_one_or ε with rfl | rfl
  · exact ⟨s, Units.mk0 _ hne, ⟨x, mx⟩, ⟨y, my⟩, rfl, (hxy.2 s mx my).symm, by simp, by simp⟩
  · have hne' : P.graded.reduce s (-⟨x, mx⟩) ≠ 0 := by rwa [map_neg, neg_ne_zero]
    refine ⟨s, Units.mk0 _ hne', -⟨x, mx⟩, -⟨y, my⟩, rfl, ?_, by simp, by simp⟩
    rw [Units.val_mk0, map_neg, map_neg, hxy.2 s mx my]

namespace PinnedData

variable (C : PinnedData R P)

/-- Elements realizing one tame operator have the same normalizer correction. -/
theorem cocycle_eq_of_realizedBy (hg : ∀ ρ ∈ B.tameField.fixingSubgroup, ρ • C.g = C.g)
    {τ : TameOperator k} {σ σ₀ : Gal(K/F)} (hσ : τ.RealizedBy B σ) (hσ₀ : τ.RealizedBy B σ₀) :
    C.cocycle σ = C.cocycle σ₀ := by
  unfold cocycle
  rw [smul_eq_of_realizedBy C hg hσ hσ₀]

/-- The permutation of simple indices depends only on the action on characters. -/
theorem simplePerm_congr {σ σ₁ : Gal(K/F)} (h : KostantGalois.PreservesPinning σ C.p)
    (h₁ : KostantGalois.PreservesPinning σ₁ C.p)
    (hw : (C.p.galoisAction σ).weightEquiv = (C.p.galoisAction σ₁).weightEquiv) :
    C.simplePerm σ h = C.simplePerm σ₁ h₁ := by
  refine Equiv.ext fun j => Subtype.ext ?_
  apply C.p.toSplitPinning.rootDatum.root.injective
  rw [simplePerm_val, simplePerm_val, RootPairing.Equiv.root_indexEquiv_eq_smul,
    RootPairing.Equiv.root_indexEquiv_eq_smul]
  change (C.p.galoisAction σ).weightEquiv _ = (C.p.galoisAction σ₁).weightEquiv _
  rw [hw]

/-- A Galois element acting trivially on characters fixes every simple index. -/
theorem simplePerm_of_trivial (σ : Gal(K/F)) (h : KostantGalois.PreservesPinning σ C.p)
    (hw : ∀ χ, (C.p.galoisAction σ).weightEquiv χ = χ) (j : C.p.base.support) :
    C.simplePerm σ h j = j := by
  apply Subtype.ext
  apply C.p.toSplitPinning.rootDatum.root.injective
  rw [simplePerm_val, RootPairing.Equiv.root_indexEquiv_eq_smul]
  exact hw _

/-- The automorphism of the root datum given by the Galois action followed by a
simple word. -/
def correctionAut (σ : Gal(K/F)) (l : List C.p.base.support) :
    RootPairing.Aut C.p.toSplitPinning.rootDatum :=
  (simpleWord C.p.toSplitPinning l).val * C.p.galoisAction σ

/-- The character action of a factored correction, in the common coordinates. -/
def correctionWeight (σ : Gal(K/F)) (l : List C.p.base.support) : D.X ≃ₗ[ℤ] D.X :=
  C.L.weight.trans ((C.correctionAut σ l).weightEquiv.trans C.L.weight.symm)

/-- The permutation of roots of a factored correction, in the common coordinates. -/
def correctionIndex (σ : Gal(K/F)) (l : List C.p.base.support) : R ≃ R :=
  (C.L.index.symm.trans (C.correctionAut σ l).indexEquiv).trans C.L.index

theorem correctionWeight_apply (σ : Gal(K/F)) (l : List C.p.base.support) (χ : D.X) :
    C.L.weight (C.correctionWeight σ l χ) =
      simpleWord C.p.toSplitPinning l • (C.p.galoisAction σ).weightEquiv (C.L.weight χ) := by
  simp only [correctionWeight, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rfl

theorem correctionWeight_eq (σ : Gal(K/F)) (l : List C.p.base.support) (χ : D.X) :
    C.correctionWeight σ l χ = C.L.weight.symm
      (simpleWord C.p.toSplitPinning l • (C.p.galoisAction σ).weightEquiv (C.L.weight χ)) := by
  rw [← correctionWeight_apply, LinearEquiv.symm_apply_apply]

theorem correctionWeight_root (σ : Gal(K/F)) (l : List C.p.base.support) (a : R) :
    C.correctionWeight σ l (D.datum.root a) = D.datum.root (C.correctionIndex σ l a) := by
  apply C.L.weight.injective
  have h1 : C.L.weight (C.correctionWeight σ l (D.datum.root a)) =
      (C.correctionAut σ l).weightEquiv (C.L.weight (D.datum.root a)) := by
    simp only [correctionWeight, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
  rw [h1]
  obtain ⟨i, rfl⟩ := C.L.index.surjective a
  rw [C.L.root, correctionIndex, Equiv.trans_apply, Equiv.trans_apply, Equiv.symm_apply_apply,
    C.L.root, RootPairing.Equiv.root_indexEquiv_eq_smul]
  rfl

/-- The word of an expansion carries the pinned simple root at its start to the
root it expands. -/
theorem word_root (hw : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K))
    {w : Words R} (e : C.Expansion w) (a : R) :
    simpleWord C.p.toSplitPinning ((w.word a).map e.b) •
        C.p.toSplitPinning.rootDatum.root (e.b (w.start a)).val =
      C.L.weight (D.datum.root a) := by
  have h1 : C.vector w e.b a ∈ weightSpace C.p.toSplitPinning.inclusion
      (simpleWord C.p.toSplitPinning ((w.word a).map e.b) •
        C.p.toSplitPinning.rootDatum.root (e.b (w.start a)).val) := by
    have hv : C.vector w e.b a = adjoint (extG C.G) K
        (((w.word a).map e.b).map C.m.simpleLift).prod
        (C.p.pinning.rootVector (e.b (w.start a))) := by
      rw [List.map_map]
      rfl
    rw [hv]
    exact PinnedWord.word_mem C.m hw _ (C.p.pinning.rootVector_mem (e.b (w.start a)))
  exact PinnedWord.eq_of_mem_weightSpace (e.nonzero a) h1 (e.mem a)

/-- The transported word sends the transported simple root to the root given by the
correction. -/
theorem sign_condition (hw : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K))
    {w : Words R} (e : C.Expansion w) (σ : Gal(K/F)) (hσ : KostantGalois.PreservesPinning σ C.p)
    (l : List C.p.base.support) (a : R) :
    simpleWord C.p.toSplitPinning (l ++ ((w.word a).map e.b).map (C.simplePerm σ hσ)) •
        C.p.toSplitPinning.rootDatum.root (C.simplePerm σ hσ (e.b (w.start a))).val =
      C.L.weight (D.datum.root (C.correctionIndex σ l a)) := by
  have happ : ∀ l₁ l₂ : List C.p.base.support, simpleWord C.p.toSplitPinning (l₁ ++ l₂) =
      simpleWord C.p.toSplitPinning l₁ * simpleWord C.p.toSplitPinning l₂ := fun l₁ l₂ => by
    simp [simpleWord, List.prod_append]
  have hroot : C.p.toSplitPinning.rootDatum.root (C.simplePerm σ hσ (e.b (w.start a))).val =
      (C.p.galoisAction σ).weightEquiv
        (C.p.toSplitPinning.rootDatum.root (e.b (w.start a)).val) := by
    rw [simplePerm_val, RootPairing.Equiv.root_indexEquiv_eq_smul]
    rfl
  have hword : (C.p.galoisAction σ).weightEquiv (simpleWord C.p.toSplitPinning
        ((w.word a).map e.b) • C.p.toSplitPinning.rootDatum.root (e.b (w.start a)).val) =
      simpleWord C.p.toSplitPinning (((w.word a).map e.b).map (C.simplePerm σ hσ)) •
        (C.p.galoisAction σ).weightEquiv
          (C.p.toSplitPinning.rootDatum.root (e.b (w.start a)).val) :=
    PinnedWord.weightEquiv_simpleWord _ hσ.based _ _
  rw [happ, mul_smul, hroot, ← hword, C.word_root hw e a, ← C.correctionWeight_apply,
    C.correctionWeight_root]

/-- Elements fixing the tame field fix the root vectors of an expansion. -/
theorem tame_root (hL : PinnedLiftGaloisStatement.{u})
    (hw : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K))
    {w : Words R} (e : C.Expansion w) (hg : ∀ ρ ∈ B.tameField.fixingSubgroup, ρ • C.g = C.g)
    (σ : Gal(K/F)) (hσ : KostantGalois.PreservesPinning σ C.p)
    (hfix : ∀ z : B.tameField, σ z.val = z.val)
    (htriv : ∀ χ, (C.p.galoisAction σ).weightEquiv χ = χ) (a : R) :
    σ • e.chart.root a = e.chart.root a := by
  have hmem : σ ∈ B.tameField.fixingSubgroup :=
    (IntermediateField.mem_fixingSubgroup_iff _ _).mpr fun z hz => hfix ⟨z, hz⟩
  have hc : C.cocycle σ = ((1 : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) ≫
      C.p.toSplitPinning.inclusion.hom.hom) *
      (([] : List C.p.base.support).map C.m.simpleLift).prod := by
    rw [cocycle, hg σ hmem, inv_mul_cancel]
    simp [MonObj.one_comp]
  have hgs := C.simplePerm_of_trivial σ hσ htriv
  have hε : adjoint (extG C.G) K
      ((([] : List C.p.base.support) ++ ((w.word a).map e.b).map (C.simplePerm σ hσ)).map
        C.m.simpleLift).prod
      (C.p.pinning.rootVector (C.simplePerm σ hσ (e.b (w.start a)))) =
      (1 : K) • C.vector w e.b a := by
    simp only [PinnedData.vector, hgs, List.nil_append, List.map_map, Function.comp_def,
      one_smul]
  have h1 : (Lie.characterValue (C.L.weight (D.datum.root a))
      (1 : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) : K) = 1 := by
    rw [Lie.characterValue, MonObj.one_comp, map_one]
    rfl
  rw [C.root_transport hw σ 1 [] hc hL e hσ a a 1 hε, h1, mul_one, one_smul]

/-- One chart realizes a transport once the corrections of chosen Galois elements
are factored through words whose character action is the transport's, and the
transported word vectors are scalar multiples of word vectors with the
prescribed graded multipliers. -/
theorem realizes_of (hL : PinnedLiftGaloisStatement.{u})
    (hw : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K))
    {w : Words R} (e : C.Expansion w) (t : Transport R k)
    (hg : ∀ ρ ∈ B.tameField.fixingSubgroup, ρ • C.g = C.g)
    (hpin : ∀ σ : Gal(K/F), KostantGalois.PreservesPinning σ C.p)
    (htriv : ∀ σ : Gal(K/F), (∀ z : B.tameField, σ z.val = z.val) →
      ∀ χ, (C.p.galoisAction σ).weightEquiv χ = χ)
    (σ₀ : TameOperator k → Gal(K/F)) (h₀ : ∀ τ : TameOperator k, τ.RealizedBy B (σ₀ τ))
    (z : TameOperator k → Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (l : TameOperator k → List C.p.base.support)
    (hc : ∀ τ : TameOperator k, C.cocycle (σ₀ τ) =
      (z τ ≫ C.p.toSplitPinning.inclusion.hom.hom) * ((l τ).map C.m.simpleLift).prod)
    (hW : ∀ (τ : TameOperator k) (σ : Gal(K/F)), τ.RealizedBy B σ → ∀ χ : D.X,
      C.L.weight (t.weight τ χ) =
        simpleWord C.p.toSplitPinning (l τ) • (C.p.galoisAction σ).weightEquiv (C.L.weight χ))
    (hroot : ∀ (τ : TameOperator k) (a : R), ∃ ε : K,
      adjoint (extG C.G) K
          ((l τ ++ ((w.word a).map e.b).map (C.simplePerm (σ₀ τ) (hpin (σ₀ τ)))).map
            C.m.simpleLift).prod
          (C.p.pinning.rootVector (C.simplePerm (σ₀ τ) (hpin (σ₀ τ)) (e.b (w.start a)))) =
        ε • C.vector w e.b (t.index τ a) ∧
      ∃ c : P.graded.piece (t.shift τ a),
        P.graded.reduce _ c = (t.residue τ a : AlgebraicClosure k) ∧
        c.val.val = (Lie.characterValue (C.L.weight (D.datum.root (t.index τ a))) (z τ) : K) * ε) :
    e.chart.Realizes t := by
  have hc₁ : ∀ (τ : TameOperator k) (σ : Gal(K/F)), τ.RealizedBy B σ → C.cocycle σ =
      (z τ ≫ C.p.toSplitPinning.inclusion.hom.hom) * ((l τ).map C.m.simpleLift).prod :=
    fun τ σ h => (C.cocycle_eq_of_realizedBy hg h (h₀ τ)).trans (hc τ)
  have hge : ∀ (τ : TameOperator k) (σ : Gal(K/F)), τ.RealizedBy B σ →
      (C.p.galoisAction σ).weightEquiv = (C.p.galoisAction (σ₀ τ)).weightEquiv := by
    intro τ σ h
    ext x
    obtain ⟨χ, rfl⟩ := C.L.weight.surjective x
    exact MulAction.injective (simpleWord C.p.toSplitPinning (l τ))
      ((hW τ σ h χ).symm.trans (hW τ (σ₀ τ) (h₀ τ) χ))
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro τ σ h hp
    exact C.torus_transport hw σ (z τ) (l τ) (hc₁ τ σ h) (t.weight τ) (hW τ σ h) hp
  · intro τ σ h X
    obtain ⟨ξ, hξ, hX⟩ := e.toral X
    obtain ⟨ξ'', hξ'', hX''⟩ := e.toral (changePoint (t.weight τ) (galoisValues σ) X)
    change σ • e.expand (X, 0) = e.expand (changePoint (t.weight τ) (galoisValues σ) X, 0)
    rw [hX, hX'']
    exact C.toral_transport hw σ (z τ) (l τ) (hc₁ τ σ h) (t.weight τ) (hW τ σ h) X ξ ξ''
      hξ hξ''
  · intro τ σ h a
    obtain ⟨ε, hε, c, hcu, hcv⟩ := hroot τ a
    refine ⟨c, hcu, ?_⟩
    have hperm : C.simplePerm σ (hpin σ) = C.simplePerm (σ₀ τ) (hpin (σ₀ τ)) :=
      C.simplePerm_congr _ _ (hge τ σ h)
    have hε₁ : adjoint (extG C.G) K
        ((l τ ++ ((w.word a).map e.b).map (C.simplePerm σ (hpin σ))).map C.m.simpleLift).prod
        (C.p.pinning.rootVector (C.simplePerm σ (hpin σ) (e.b (w.start a)))) =
        ε • C.vector w e.b (t.index τ a) := by
      rw [hperm]
      exact hε
    rw [hcv]
    exact C.root_transport hw σ (z τ) (l τ) (hc₁ τ σ h) hL e (hpin σ) a (t.index τ a) ε hε₁
  · intro σ hfix a
    exact C.tame_root hL hw e hg σ (hpin σ) hfix (htriv σ hfix) a

end PinnedData

namespace PinnedData.Matched

variable {C : PinnedData R P} {E : PinnedData R Q} {b : C.p.base.support ≃ E.p.base.support}
  (hm : C.Matched E b)
include hm

theorem weight_eq {τ : TameOperator k} {σ σ₁ : Gal(K/F)} {σ' : Gal(K'/F')}
    (hσ : τ.RealizedBy B σ) (hσ₁ : τ.RealizedBy B σ₁) (hσ' : τ.RealizedBy B' σ') :
    (C.p.galoisAction σ).weightEquiv = (C.p.galoisAction σ₁).weightEquiv := by
  ext x
  obtain ⟨χ, rfl⟩ := C.L.weight.surjective x
  exact C.L.weight.symm.injective
    ((hm.action τ σ σ' hσ hσ' χ).trans (hm.action τ σ₁ σ' hσ₁ hσ' χ).symm)

theorem weight_eq' {τ : TameOperator k} {σ : Gal(K/F)} {σ' σ₁' : Gal(K'/F')}
    (hσ : τ.RealizedBy B σ) (hσ' : τ.RealizedBy B' σ') (hσ₁' : τ.RealizedBy B' σ₁') :
    (E.p.galoisAction σ').weightEquiv = (E.p.galoisAction σ₁').weightEquiv := by
  ext x
  obtain ⟨χ, rfl⟩ := E.L.weight.surjective x
  exact E.L.weight.symm.injective
    ((hm.action τ σ σ' hσ hσ' χ).symm.trans (hm.action τ σ σ₁' hσ hσ₁' χ))

theorem weight_trivial (σ : Gal(K/F)) (hσ : ∀ z : B.tameField, σ z.val = z.val) (χ) :
    (C.p.galoisAction σ).weightEquiv χ = χ := by
  obtain ⟨τ₀, h₀⟩ := exists_operator_of_fixes B
  obtain ⟨σ', hσ'⟩ := exists_realizedBy B' τ₀
  rw [hm.weight_eq (h₀ σ hσ) (h₀ 1 fun _ => rfl) hσ', map_one]
  rfl

theorem weight_trivial' (σ' : Gal(K'/F')) (hσ' : ∀ z : B'.tameField, σ' z.val = z.val) (χ) :
    (E.p.galoisAction σ').weightEquiv χ = χ := by
  obtain ⟨τ₀, h₀⟩ := exists_operator_of_fixes B'
  obtain ⟨σ, hσ⟩ := exists_realizedBy B τ₀
  rw [hm.weight_eq' hσ (h₀ σ' hσ') (h₀ 1 fun _ => rfl), map_one]
  rfl

/-- Galois elements realizing the same tame operator permute corresponding simple
indices. -/
theorem simplePerm_eq {τ : TameOperator k} {σ : Gal(K/F)} {σ' : Gal(K'/F')}
    (hσ : τ.RealizedBy B σ) (hσ' : τ.RealizedBy B' σ') (j : C.p.base.support) :
    E.simplePerm σ' (hm.pinned' σ') (b j) = b (C.simplePerm σ (hm.pinned σ) j) := by
  have hE : ∀ i, D.datum.root (E.L.index i) =
      E.L.weight.symm (E.p.toSplitPinning.rootDatum.root i) := fun i => by
    rw [← E.L.root, LinearEquiv.symm_apply_apply]
  have hC : ∀ i, D.datum.root (C.L.index i) =
      C.L.weight.symm (C.p.toSplitPinning.rootDatum.root i) := fun i => by
    rw [← C.L.root, LinearEquiv.symm_apply_apply]
  apply Subtype.ext
  apply E.L.index.injective
  rw [← hm.index]
  apply Subtype.ext
  apply D.datum.root.injective
  change D.datum.root (E.L.index ((E.p.galoisAction σ').indexEquiv (b j).val)) =
    D.datum.root (C.L.index ((C.p.galoisAction σ).indexEquiv j.val))
  rw [hE, hC, RootPairing.Equiv.root_indexEquiv_eq_smul,
    RootPairing.Equiv.root_indexEquiv_eq_smul, ← E.L.root, ← C.L.root, ← hm.index j]
  exact (hm.action τ σ σ' hσ hσ' _).symm

/-- The character action of a correction factored on the first group is the one
of the corresponding factorization on the second group. -/
theorem weight_transport {τ : TameOperator k} {σ : Gal(K/F)} {σ' : Gal(K'/F')}
    (hσ : τ.RealizedBy B σ) (hσ' : τ.RealizedBy B' σ') (l : List C.p.base.support) (χ : D.X) :
    E.L.weight (C.correctionWeight σ l χ) =
      simpleWord E.p.toSplitPinning (l.map b) •
        (E.p.galoisAction σ').weightEquiv (E.L.weight χ) := by
  have h1 := hm.action τ σ σ' hσ hσ' χ
  obtain ⟨ψ, hψ⟩ := C.L.weight.surjective ((C.p.galoisAction σ).weightEquiv (C.L.weight χ))
  rw [← hψ, LinearEquiv.symm_apply_apply] at h1
  have hE : (E.p.galoisAction σ').weightEquiv (E.L.weight χ) = E.L.weight ψ := by
    rw [h1, LinearEquiv.apply_symm_apply]
  rw [C.correctionWeight_eq, ← hψ, simpleWord_transport C.L E.L b hm.index l ψ, ← hE,
    LinearEquiv.apply_symm_apply]
  exact rfl

/-- The two transported word vectors differ from the two word vectors at the image
root by one common sign. -/
theorem sign_pair (hS : PinnedWordSignStatement.{u,v})
    (hw : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K))
    {w : Words R} (e : C.Expansion w) (e' : E.Expansion w) (hb : e'.b = e.b.trans b)
    {τ : TameOperator k} {σ : Gal(K/F)} {σ' : Gal(K'/F')}
    (hσ : τ.RealizedBy B σ) (hσ' : τ.RealizedBy B' σ') (l : List C.p.base.support) (a : R) :
    ∃ ε : ℤˣ,
      adjoint (extG C.G) K
          ((l ++ ((w.word a).map e.b).map (C.simplePerm σ (hm.pinned σ))).map
            C.m.simpleLift).prod
          (C.p.pinning.rootVector (C.simplePerm σ (hm.pinned σ) (e.b (w.start a)))) =
        ((ε : ℤ) : K) • C.vector w e.b (C.correctionIndex σ l a) ∧
      adjoint (extG' E.G) K'
          ((l.map b ++ ((w.word a).map e'.b).map (E.simplePerm σ' (hm.pinned' σ'))).map
            E.m.simpleLift).prod
          (E.p.pinning.rootVector (E.simplePerm σ' (hm.pinned' σ') (e'.b (w.start a)))) =
        ((ε : ℤ) : K') • E.vector w e'.b (C.correctionIndex σ l a) := by
  have hcond := (C.sign_condition hw e σ (hm.pinned σ) l a).trans
    (C.word_root hw e (C.correctionIndex σ l a)).symm
  have hK : ∃ y : K, y ≠ 0 ∧ 1 + y ≠ 0 := by
    have := infinite_of_isSepClosed K
    exact exists_ne_zero_one_add_ne_zero K
  have hK' : ∃ y : K', y ≠ 0 ∧ 1 + y ≠ 0 := by
    have := infinite_of_isSepClosed K'
    exact exists_ne_zero_one_add_ne_zero K'
  obtain ⟨ε, h1, h2⟩ := hS C.m E.m b hK hK' (pairing_transport C.L E.L b hm.index) _ _ _ _
    hcond
  have hperm := hm.simplePerm_eq hσ hσ'
  have he' : ∀ j, e'.b j = b (e.b j) := fun j => by rw [hb]; rfl
  refine ⟨ε, ?_, ?_⟩
  · rw [Int.cast_smul_eq_zsmul]
    refine h1.trans ?_
    congr 1
    rw [PinnedData.vector, List.map_map]
    rfl
  · rw [Int.cast_smul_eq_zsmul]
    have hl : (l ++ ((w.word a).map e.b).map (C.simplePerm σ (hm.pinned σ))).map b =
        l.map b ++ ((w.word a).map e'.b).map (E.simplePerm σ' (hm.pinned' σ')) := by
      simp only [List.map_append, List.map_map, Function.comp_def, he', hperm]
    have hi : b (C.simplePerm σ (hm.pinned σ) (e.b (w.start a))) =
        E.simplePerm σ' (hm.pinned' σ') (e'.b (w.start a)) := by
      rw [he', hperm]
    have h2' : adjoint (extG' E.G) K'
          ((l.map b ++ ((w.word a).map e'.b).map (E.simplePerm σ' (hm.pinned' σ'))).map
            E.m.simpleLift).prod
          (E.p.pinning.rootVector (E.simplePerm σ' (hm.pinned' σ') (e'.b (w.start a)))) =
        (ε : ℤ) • adjoint (extG' E.G) K'
          ((((w.word (C.correctionIndex σ l a)).map e.b).map b).map E.m.simpleLift).prod
          (E.p.pinning.rootVector (b (e.b (w.start (C.correctionIndex σ l a))))) := by
      rw [← hl, ← hi]
      exact h2
    rw [h2']
    congr 1
    have hw₂ : (((w.word (C.correctionIndex σ l a)).map e.b).map b).map E.m.simpleLift =
        (w.word (C.correctionIndex σ l a)).map (fun j => E.m.simpleLift (e'.b j)) := by
      rw [List.map_map, List.map_map]
      exact List.map_inj_left.mpr fun j _ => by
        simp only [Function.comp_apply, he']
    rw [hw₂, ← he']
    rfl

/-- One common graded piece and residue for the multipliers on both groups. -/
theorem joint_root (hS : PinnedWordSignStatement.{u,v})
    (hw : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K))
    {w : Words R} (e : C.Expansion w) (e' : E.Expansion w) (hb : e'.b = e.b.trans b)
    {τ : TameOperator k} {σ : Gal(K/F)} {σ' : Gal(K'/F')}
    (hσ : τ.RealizedBy B σ) (hσ' : τ.RealizedBy B' σ')
    (z : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K)
    (z' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K') (l : List C.p.base.support)
    (hgr : ∀ χ : D.X, ∃ (x : B.tameField) (y : B'.tameField),
      (Lie.characterValue (C.L.weight χ) z).val = x.val ∧
      (Lie.characterValue (E.L.weight χ) z').val = y.val ∧
      SameGradedTerm P.graded Q.graded x y) (a : R) :
    ∃ (s : ℚ) (u : (AlgebraicClosure k)ˣ),
      (∃ ε : K,
        adjoint (extG C.G) K
            ((l ++ ((w.word a).map e.b).map (C.simplePerm σ (hm.pinned σ))).map
              C.m.simpleLift).prod
            (C.p.pinning.rootVector (C.simplePerm σ (hm.pinned σ) (e.b (w.start a)))) =
          ε • C.vector w e.b (C.correctionIndex σ l a) ∧
        ∃ c : P.graded.piece s, P.graded.reduce s c = (u : AlgebraicClosure k) ∧
          c.val.val = (Lie.characterValue
            (C.L.weight (D.datum.root (C.correctionIndex σ l a))) z : K) * ε) ∧
      (∃ ε : K',
        adjoint (extG' E.G) K'
            ((l.map b ++ ((w.word a).map e'.b).map (E.simplePerm σ' (hm.pinned' σ'))).map
              E.m.simpleLift).prod
            (E.p.pinning.rootVector (E.simplePerm σ' (hm.pinned' σ') (e'.b (w.start a)))) =
          ε • E.vector w e'.b (C.correctionIndex σ l a) ∧
        ∃ c : Q.graded.piece s, Q.graded.reduce s c = (u : AlgebraicClosure k) ∧
          c.val.val = (Lie.characterValue
            (E.L.weight (D.datum.root (C.correctionIndex σ l a))) z' : K') * ε) := by
  obtain ⟨ε, h1, h2⟩ := hm.sign_pair hS hw e e' hb hσ hσ' l a
  obtain ⟨x, y, hx, hy, hxy⟩ := hgr (D.datum.root (C.correctionIndex σ l a))
  have hx0 : x ≠ 0 := fun h0 => by
    rw [h0] at hx
    exact (Units.ne_zero _) hx
  obtain ⟨s, u, c, c', hcu, hcu', hcv, hcv'⟩ := exists_graded_pair hx0 hxy ε
  exact ⟨s, u, ⟨_, h1, c, hcu, by rw [hcv, hx]⟩, ⟨_, h2, c', hcu', by rw [hcv', hy]⟩⟩

/-- Compatible word expansions of matched pinned data realize one common transport,
given the sign comparison of word vectors, the Galois transport of pinned simple
lifts and invertible Weyl orders. -/
theorem transport_of_sign (hS : PinnedWordSignStatement.{u,v})
    (hL : PinnedLiftGaloisStatement.{u}) (hL' : PinnedLiftGaloisStatement.{v})
    (hw : IsUnit (Nat.card C.p.toSplitPinning.rootDatum.weylGroup : K))
    (hw' : IsUnit (Nat.card E.p.toSplitPinning.rootDatum.weylGroup : K'))
    {w : Words R} (e : C.Expansion w) (e' : E.Expansion w) (hb : e'.b = e.b.trans b) :
    ∃ t : Transport R k, e.chart.Realizes t ∧ e'.chart.Realizes t := by
  choose σ hσ using exists_realizedBy B (k := k)
  choose σ' hσ' using exists_realizedBy B' (k := k)
  choose z z' l hc hc' hgr using fun τ => hm.products.2.2 τ (σ τ) (σ' τ) (hσ τ) (hσ' τ)
  choose s u hroot using fun τ a =>
    hm.joint_root hS hw e e' hb (hσ τ) (hσ' τ) (z τ) (z' τ) (l τ) (hgr τ) a
  refine ⟨⟨fun τ => C.correctionWeight (σ τ) (l τ), fun τ => C.correctionIndex (σ τ) (l τ),
    fun τ a => C.correctionWeight_root (σ τ) (l τ) a, s, u⟩, ?_, ?_⟩
  · refine C.realizes_of hL hw e _ hm.products.1 hm.pinned hm.weight_trivial σ hσ z l hc ?_
      (fun τ a => (hroot τ a).1)
    intro τ σ₁ h₁ χ
    change C.L.weight (C.correctionWeight (σ τ) (l τ) χ) = _
    rw [hm.weight_eq h₁ (hσ τ) (hσ' τ)]
    exact C.correctionWeight_apply _ _ χ
  · refine E.realizes_of hL' hw' e' _ hm.products.2.1 hm.pinned' hm.weight_trivial' σ' hσ' z'
      (fun τ => (l τ).map b) hc' ?_ (fun τ a => (hroot τ a).2)
    intro τ σ₁ h₁ χ
    exact hm.weight_transport (hσ τ) h₁ (l τ) χ

end PinnedData.Matched

/-- The common transport, given the sign comparison of word vectors and the Galois
transport of pinned simple lifts. -/
theorem pinnedTransport_of (hS : PinnedWordSignStatement.{u,v})
    (hL : PinnedLiftGaloisStatement.{u}) (hL' : PinnedLiftGaloisStatement.{v}) :
    PinnedTransportStatement.{i,x,y,r,u,v} := by
  intro D R k _ _ F _ _ _ _ A B P F' _ _ _ _ A' B' Q C E b N hp hr hm w e e' hb
  exact hm.transport_of_sign hS hL hL' (weyl_isUnit_of_good A C.L hp hr)
    (weyl_isUnit_of_good A' E.L hp hr) e e' hb

end Langlands.Endoscopy.Weighted.Facet
