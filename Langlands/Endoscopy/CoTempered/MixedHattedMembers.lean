import Langlands.Endoscopy.CoTempered.MixedHatted
import Langlands.Endoscopy.Parameter.TensorBlocksProof
import Langlands.Endoscopy.Parameter.TensorWeights
import Langlands.Endoscopy.Parameter.ArthurWeights
import Langlands.Endoscopy.ECR.GoodParity
import Langlands.Representation.Filtration.RepresentationLength
import Langlands.Endoscopy.Parameter.ArthurParity
import Langlands.Correspondence.HenniartExtensionDual
import Langlands.Weil.Representation.IsomorphismInvarianceProof

/-! # Members of the hatted auxiliary family -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Parameter Parameter.LocalKind Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne
open Langlands.VirtualRepresentation.Weil
open scoped Classical

universe u

namespace MixedHattedMembers

/-- A sum over `Fin a` for a dimension `a` equal to one. -/
theorem sum_fin_of_eq_one {M : Type*} [AddCommMonoid M] {a : ℕ+} (ha : (a : ℕ) = 1)
    (f : Fin a → M) : ∑ r, f r = f ⟨0, by omega⟩ := by
  obtain rfl : a = 1 := PNat.eq ha
  exact Fin.sum_univ_one f

/-- `arthurEntry a` for a dimension `a` equal to one. -/
theorem arthurEntry_of_eq_one {a : ℕ+} (ha : (a : ℕ) = 1) (y : SL₂) (l m : Fin a) :
    GlobalGL.arthurEntry a y l m = 1 := by
  obtain rfl : a = 1 := PNat.eq ha
  exact TensorBlocks.arthurEntry_one y l m

/-- Parity depends on the conjugation data only through the action and the square. -/
theorem hasParity_congr {Γ : Type*} [Group Γ] {D D' : ConjugationData Γ} {N : ℕ}
    {ρ : Γ →* ComplexGL N} {ε : ℂ} (hc : ∀ g, D.c g = D'.c g) (hd : D.d = D'.d) :
    HasParity D ρ ε ↔ HasParity D' ρ ε := by
  simp only [HasParity, IsInvariantPairing, hc, hd]

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The conjugation data of a `StarFactors` on the A-source is that of the family. -/
theorem hasParity_action_iff (lift : Option (QuadraticWeilLift F E)) {N : ℕ}
    (ρ : ASource nonarchimedean (weilSubgroup F E) →* ComplexGL N) (ε : ℂ) :
    HasParity (((MainDiagram.weilAction lift).prodTrivial SL₂).prodTrivial SL₂) ρ ε ↔
      HasParity (match lift with
        | none => ConjugationData.untwisted _
        | some s => s.aData) ρ ε := by
  cases lift with
  | none => exact hasParity_congr (fun _ => rfl) rfl
  | some s => exact Iff.rfl

/-- Exchanging the two copies of `SL₂` preserves parity for conjugation data acting on the
Weil factor alone. -/
theorem hasParity_swap (D : ConjugationData (weilSubgroup F E)) {N : ℕ}
    {ψ : ARep nonarchimedean (weilSubgroup F E) N} {ε : ℂ}
    (h : HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) ψ.val ε) :
    HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) (swapRep ψ).val ε := by
  let f : ASource nonarchimedean (weilSubgroup F E) →* ASource nonarchimedean (weilSubgroup F E) :=
    { toFun := fun x => ((x.1.1, x.2), x.1.2)
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have h' := h.pullback (D' := (D.prodTrivial SL₂).prodTrivial SL₂) f 1
    (fun _ => Prod.ext (Prod.ext rfl rfl) rfl) (map_one _)
    (fun _ => Commute.one_left _) (by rw [one_mul, one_mul]; rfl)
  exact h'

/-- Swapping a tensor block `φ ⊠ S_n` whose first factor is trivial on the Deligne
`SL₂` gives the block `φ ⊠ S_n ⊠ S_1`. -/
theorem simConj_swap_tensor {m n : ℕ+} (φ : LRep nonarchimedean (weilSubgroup F E) m)
    (ψ : ARep nonarchimedean (weilSubgroup F E) ((m : ℕ) * n))
    (h : GlobalGL.TensorFormula m n φ ψ.val) (hφ : ∀ y : SL₂, φ.val (1, y) = 1) :
    SimConj (fun t => ((swapRep ψ).val t).val) (arthurBlock φ n 1) := by
  let e : (Fin m × Fin n) × Fin ((1 : ℕ+) : ℕ) ≃ Fin ((m : ℕ) * n) :=
    { toFun := fun x => finProdFinEquiv x.1
      invFun := fun k => (finProdFinEquiv.symm k, 0)
      left_inv := by
        rintro ⟨x, u⟩
        simp only [Equiv.symm_apply_apply, Prod.mk.injEq, true_and]
        exact Fin.ext (by have := u.isLt; change (u : ℕ) < 1 at this; change 0 = (u : ℕ); omega)
      right_inv := fun k => by simp only [Equiv.apply_symm_apply] }
  refine ⟨e, 1, fun t => ?_⟩
  rw [Units.val_one, one_mul, mul_one]
  apply (eq_reindex_iff e _ _).mpr
  rintro ⟨⟨i, r⟩, u⟩ ⟨⟨j, s⟩, v⟩
  have hw : φ.val (t.1.1, t.2) = φ.val (t.1.1, 1) := by
    rw [show ((t.1.1, t.2) : LSource nonarchimedean (weilSubgroup F E)) =
      (t.1.1, 1) * (1, t.2) from Prod.ext (mul_one _).symm (one_mul _).symm, map_mul, hφ,
      mul_one]
  change (ψ.val ((t.1.1, t.2), t.1.2)).val (finProdFinEquiv (i, r))
    (finProdFinEquiv (j, s)) = _
  rw [h, hw, arthurBlock, TensorBlocks.arthurEntry_one, mul_one]

/-- With Deligne dimension one, the Weil–Deligne factor `δ` of the GL block is trivial on
the Deligne `SL₂`. -/
theorem delta_trivial (X : StarFactors.{u}) (ha : (X.a : ℕ) = 1) (y : SL₂) :
    X.δ.val (1, y) = 1 := by
  apply Units.ext
  ext k k'
  obtain ⟨⟨j, l⟩, rfl⟩ := finProdFinEquiv.surjective k
  obtain ⟨⟨j', l'⟩, rfl⟩ := finProdFinEquiv.surjective k'
  obtain rfl : l = l' := Fin.ext (by have := l.isLt; have := l'.isLt; omega)
  rw [X.deligne, map_one, arthurEntry_of_eq_one ha, mul_one, Units.val_one, Units.val_one,
    Matrix.one_apply, Matrix.one_apply]
  simp only [finProdFinEquiv.injective.eq_iff, Prod.mk.injEq, and_true]

/-- The swapped GL block is `δ ⊠ S_b ⊠ S_1`. -/
theorem simConj_swap_gl (X : StarFactors.{u}) (ha : (X.a : ℕ) = 1) :
    SimConj (fun t => ((swapRep X.gl).val t).val) (arthurBlock X.δ X.b 1) :=
  simConj_swap_tensor (m := X.h * X.a) (n := X.b) X.δ X.gl X.arthur (delta_trivial X ha)

/-- A matrix representation with a nonzero multiset of constituents is continuous. -/
theorem continuous_of_constituents {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ}
    {ρ : G →* ComplexGL N} {b : IrreducibleBasis.{_,0} G} (h : matrixConstituents ρ = {b}) :
    (matrixObject ρ).IsContinuous := by
  by_contra hc
  simp only [matrixConstituents, hc, ↓reduceDIte] at h
  exact Multiset.singleton_ne_zero b h.symm

/-- The constituents of a continuous object are the classes of the factors of its chosen
composition series. -/
theorem weilConstituents_eq_sum {G : Type*} [Group G] [TopologicalSpace G]
    (A : FiniteRepresentation.ContinuousObjects.{_,0} G) :
    weilConstituents A = ∑ i : Fin (ExactCoefficients.seriesLength A),
      {ExactCoefficients.basisOf
        (FiniteRepresentation.continuousFiltrationGraded A (ExactCoefficients.series A) i)
        (ExactCoefficients.series_hasSimpleFactors A i)} := by
  apply Multiset.ext.mpr
  intro b
  apply Nat.cast_injective (R := ℤ)
  rw [weilConstituents_count, ExactCoefficients.coefficients, ExactCoefficients.seriesSum,
    Finsupp.finsetSum_apply,Multiset.count_sum', Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Multiset.count_singleton, Langlands.VirtualRepresentation.generator, Finsupp.single_apply]
  split_ifs <;> simp_all

/-- A matrix representation with a single constituent is irreducible. -/
theorem isIrreducible_of_constituents {G : Type*} [Group G] [TopologicalSpace G] {N : ℕ}
    {ρ : G →* ComplexGL N} {b : IrreducibleBasis.{_,0} G} (h : matrixConstituents ρ = {b}) :
    (matrixObject ρ).IsIrreducible := by
  have hc := continuous_of_constituents h
  have hw : weilConstituents ⟨matrixObject ρ, hc⟩ = {b} := (dite_eq_left hc).symm.trans h
  have hn := congrArg Multiset.card hw
  have hs := weilConstituents_eq_sum (G := G) ⟨matrixObject ρ, hc⟩
  rw [hs, Multiset.card_sum] at hn
  simp only [Multiset.card_singleton, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, mul_one] at hn
  have hl := repLength_eq_of_hasSimpleFactors _
    (ExactCoefficients.series_hasSimpleFactors ⟨matrixObject ρ, hc⟩)
  rw [hn] at hl
  exact repLength_eq_one_iff.mp (by exact_mod_cast hl)

/-- The Weil part of `δ` has the constituents of `ρ` when the Deligne dimension is one. -/
theorem constituents_delta (X : StarFactors.{u}) (ha : (X.a : ℕ) = 1)
    {b : IrreducibleBasis.{u,0} (weilSubgroup X.F X.E)} (hρ : matrixConstituents X.ρ = {b}) :
    matrixConstituents (wdWeil (artinNorm X.F X.E) X.δ) = {b} := by
  have hc := continuous_of_constituents hρ
  have hW : (matrixObject (wdWeil (artinNorm X.F X.E) X.δ)).IsContinuous :=
    wdWeil_matrixContinuous (m := X.h * X.a) _ X.δ
  have hE : ∀ (w : weilSubgroup X.F X.E) (i j : Fin X.h) (r s : Fin X.a),
      ((wdWeil (artinNorm X.F X.E) X.δ) w).val (finProdFinEquiv (i,r))
        (finProdFinEquiv (j,s)) = (X.ρ w).val i j *
          (if r = s then ((artinNorm X.F X.E).arthurWeight X.a r w : ℂ) else 0) := by
    intro w i j r s
    change (X.δ.val (w, (artinNorm X.F X.E).diagonal w)).val _ _ = _
    rw [X.deligne, arthurEntry_diagonal]
  have hT := matrixConstituents_tensor (m := X.h) (n := X.a)
    (wdWeil (artinNorm X.F X.E) X.δ) X.ρ
    (fun r => (artinNorm X.F X.E).arthurWeight X.a r) hW hc hE
  have h0 : (artinNorm X.F X.E).arthurWeight X.a ⟨0, by omega⟩ = 1 := by
    simp [WeilNorm.arthurWeight, ha]
  rw [hT, hρ, sum_fin_of_eq_one ha, h0, twistBasisEquiv_one, Multiset.map_singleton,
    Equiv.refl_apply]

/-- Two matrix representations with the same single constituent are equivalent. -/
theorem equiv_of_constituents {G : Type*} [Group G] [TopologicalSpace G] {N M : ℕ}
    {ρ : G →* ComplexGL N} {σ : G →* ComplexGL M} {b : IrreducibleBasis.{_,0} G}
    (hρ : matrixConstituents ρ = {b}) (hσ : matrixConstituents σ = {b}) :
    Nonempty (FiniteRepresentation.Equiv (matrixObject ρ) (matrixObject σ)) := by
  have key : ∀ {K : ℕ} {τ : G →* ComplexGL K}, matrixConstituents τ = {b} →
      Nonempty (FiniteRepresentation.Equiv (matrixObject τ)
        (ExactCoefficients.representative b)) := by
    intro K τ hτ
    have hc := continuous_of_constituents hτ
    have hi := isIrreducible_of_constituents hτ
    have he := weilConstituents_irreducible ⟨matrixObject τ, hc⟩ hi
    have hb : ExactCoefficients.basisOf ⟨matrixObject τ, hc⟩ hi = b :=
      Multiset.singleton_inj.mp (he.symm.trans ((dite_eq_left hc).symm.trans hτ))
    exact (ExactCoefficients.basisOf_eq_iff _ hi b).mp hb
  obtain ⟨f⟩ := key hρ
  obtain ⟨g⟩ := key hσ
  exact ⟨f.trans g.symm⟩

/-- Parities with the same single constituent determine the parity of the lengths. -/
theorem even_iff_of_parity {G : Type*} [Group G] [TopologicalSpace G]
    {D : ConjugationData G} {N M : ℕ} {ρ : G →* ComplexGL N} {σ : G →* ComplexGL M}
    {b : IrreducibleBasis.{_,0} G} (hρ : matrixConstituents ρ = {b})
    (hσ : matrixConstituents σ = {b}) {ε : ℂ} {n n' : ℕ} (hn : 0 < n) (hn' : 0 < n')
    (h : HasParity D ρ (ε * (-1) ^ (n - 1))) (h' : HasParity D σ (ε * (-1) ^ (n' - 1))) :
    Even n ↔ Even n' := by
  obtain ⟨e⟩ := equiv_of_constituents hρ hσ
  have hε : ε ≠ 0 := by
    rintro rfl
    rcases h.1 with h0 | h0 <;> norm_num at h0
  have heq := mul_left_cancel₀ hε (HasParity.unique (isIrreducible_of_constituents hρ) h
    (HasParity.pull e h'))
  have hd := congrArg (fun z : ℂ => z * (-1)) heq
  rw [← pow_succ, ← pow_succ, Nat.sub_add_cancel hn, Nat.sub_add_cancel hn'] at hd
  have ht : (-1 : ℂ) ≠ 1 := by norm_num
  rw [← neg_one_pow_eq_one_iff_even ht, hd, neg_one_pow_eq_one_iff_even ht]

/-- With trivial Deligne part, the Weil–Deligne restriction is the restriction to the Weil
factor. -/
theorem wdWeil_eq_comp {m : ℕ} (φ : LRep nonarchimedean (weilSubgroup F E) m)
    (hφ : ∀ y : SL₂, φ.val (1, y) = 1) :
    wdWeil (artinNorm F E) φ = φ.val.comp ((MonoidHom.id _).prod 1) := by
  apply MonoidHom.ext
  intro w
  change φ.val (w, (artinNorm F E).diagonal w) = φ.val (w, 1)
  rw [show ((w, (artinNorm F E).diagonal w) : LSource nonarchimedean (weilSubgroup F E)) =
    (w, 1) * (1, (artinNorm F E).diagonal w) from Prod.ext (mul_one w).symm (one_mul _).symm,
    map_mul, hφ, mul_one]

/-- The parity of the first factor of a tensor block with trivial Deligne part. -/
theorem weil_parity (D : ConjugationData (weilSubgroup F E)) {m n : ℕ+}
    {φ : LRep nonarchimedean (weilSubgroup F E) m}
    {ψ : ARep nonarchimedean (weilSubgroup F E) (m.val * n.val)}
    (h : GlobalGL.TensorFormula m n φ ψ.val) (hφ : ∀ y : SL₂, φ.val (1, y) = 1) {ε : ℂ}
    (hp : HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) ψ.val ε) :
    HasParity D (wdWeil (artinNorm F E) φ) (ε * (-1) ^ (n.val - 1)) := by
  have h1 := h.parity_first (G := weilSubgroup F E) (k := nonarchimedean)
    (D := D.prodTrivial SL₂) hp
  rw [wdWeil_eq_comp φ hφ]
  exact h1.pullback _ 1 (fun _ => rfl) (map_one _) (fun _ => Commute.one_left _)
    (by rw [one_mul, one_mul]; rfl)

open Langlands.VirtualRepresentation ExactCoefficients in
/-- The constituents of a continuous object equivalent to its dual are stable under duality. -/
theorem dualBasis_stable (A : FiniteRepresentation.ContinuousObjects.{u,0} (weilSubgroup F E))
    (e : FiniteRepresentation.Equiv A.val (FiniteRepresentation.dual A.val)) :
    (weilConstituents A).map dualBasisEquiv = weilConstituents A := by
  have he : dualLatticeEquiv (coefficients A) = coefficients A := by
    apply realizeExact_injective
    rw [realizeExact_dualLatticeEquiv, coefficients, realizeExact_seriesSum]
    erw [ExactGrothendieckGroup.continuousDual_ofRepresentation]
    exact ExactGrothendieckGroup.ofRepresentation_eq_of_equiv _ e.symm
  apply Multiset.ext.mpr
  intro b
  obtain ⟨b,rfl⟩ := dualBasisEquiv.surjective b
  rw [Multiset.count_map_eq_count' _ _ dualBasisEquiv.injective]
  apply Nat.cast_injective (R := ℤ)
  rw [weilConstituents_count,weilConstituents_count]
  exact (dualLatticeEquiv_coefficient _ b).symm.trans
    (congrArg (fun f => f (dualBasisEquiv b)) he)

open Matrix in
/-- A matrix representation of the Weil group with a single constituent and a form of some
parity has a self-dual constituent. -/
theorem dual_fixed (lift : Option (QuadraticWeilLift F E)) {N : ℕ}
    {τ : weilSubgroup F E →* ComplexGL N} {b : IrreducibleBasis.{u,0} (weilSubgroup F E)}
    (hc : matrixConstituents τ = {b}) {η : ℂ}
    (hp : HasParity (MainDiagram.weilAction lift) τ η) :
    MixedRank.dual lift b = b := by
  obtain ⟨_, B, hB, _⟩ := hp
  have hcont := continuous_of_constituents hc
  have hw : weilConstituents ⟨matrixObject τ, hcont⟩ = {b} :=
    (dite_eq_left hcont).symm.trans hc
  cases lift with
  | none =>
    have hs := dualBasis_stable ⟨matrixObject τ, hcont⟩
      (Representation.Equiv.mk (LinearMap.BilinForm.toDual _ hB.1.flip) (by
        intro w
        apply LinearMap.ext
        intro y
        apply LinearMap.ext
        intro x
        change B x ((τ w).val *ᵥ y) = B ((τ w⁻¹).val *ᵥ x) y
        have hi : B ((τ w).val *ᵥ ((τ w⁻¹).val *ᵥ x)) ((τ w).val *ᵥ y) =
            B ((τ w⁻¹).val *ᵥ x) y := hB.2 w _ y
        erw [Matrix.mulVec_mulVec, ← Units.val_mul, ← map_mul, mul_inv_cancel, map_one,
          Units.val_one, Matrix.one_mulVec] at hi
        exact hi))
    rw [hw, Multiset.map_singleton] at hs
    exact Multiset.singleton_inj.mp hs
  | some s =>
    have hs := s.weilConstituents_stable ⟨matrixObject τ, hcont⟩ (s.pairingEquiv τ hB)
    rw [hw, Multiset.map_singleton] at hs
    exact Multiset.singleton_inj.mp hs

/-- Simultaneously conjugate matrix representations are equivalent. -/
theorem equiv_of_simConj {G : Type*} [Group G] {N M : ℕ} {ρ : G →* ComplexGL N}
    {σ : G →* ComplexGL M} (h : SimConj (fun g => (ρ g).val) (fun g => (σ g).val)) :
    Nonempty (FiniteRepresentation.Equiv (matrixObject ρ) (matrixObject σ)) := by
  obtain ⟨e, P, hP⟩ := h
  let A : Matrix (Fin M) (Fin N) ℂ := (P : Matrix (Fin N) (Fin N) ℂ).submatrix e (Equiv.refl _)
  let B : Matrix (Fin N) (Fin M) ℂ :=
    ((P⁻¹ : (Matrix (Fin N) (Fin N) ℂ)ˣ) : Matrix (Fin N) (Fin N) ℂ).submatrix (Equiv.refl _) e
  have hAB : A * B = 1 := by
    simp only [A, B]
    rw [Matrix.submatrix_mul_equiv, Units.mul_inv, Matrix.submatrix_one_equiv]
  have hBA : B * A = 1 := by
    simp only [A, B]
    rw [Matrix.submatrix_mul_equiv, Units.inv_mul, Matrix.submatrix_one_equiv]
  have hA : ∀ g, A * (ρ g).val = (σ g).val * A := by
    intro g
    ext i j
    have hg := congrFun (congrFun (hP g) (e i)) j
    simp only [Matrix.mul_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
      Equiv.symm_apply_apply] at hg
    simp only [A, Matrix.mul_apply, Matrix.submatrix_apply, Equiv.refl_apply]
    rw [hg]
    exact Fintype.sum_equiv e.symm _ _ (fun k => by simp)
  refine ⟨Representation.Equiv.mk (Matrix.toLin'OfInv hBA hAB) ?_⟩
  intro g
  change (Matrix.toLin' A).comp (Matrix.toLin' (ρ g).val) =
    (Matrix.toLin' (σ g).val).comp (Matrix.toLin' A)
  rw [← Matrix.toLin'_mul, ← Matrix.toLin'_mul, hA]

/-- The tensor model `τ ⊠ S_a ⊠ S_b` of an Arthur block, reading `τ` at the trivial Deligne
coordinate. -/
def arthurTensor {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h) (a b : ℕ+) :
    ASource nonarchimedean (weilSubgroup F E) →* ComplexGL (h * (a * b)) :=
  tensorGL.comp (((τ.val.comp ((MonoidHom.id _).prod 1)).comp
    ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))).prod
    (tensorGL.comp (((GlobalGL.arthurHom a).comp
      ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _))).prod
      ((GlobalGL.arthurHom b).comp (MonoidHom.snd _ _)))))

/-- The lexicographic coordinates of the tensor model. -/
def arthurIndex (h a b : ℕ) : Fin (h * (a * b)) ≃ (Fin h × Fin a) × Fin b :=
  finProdFinEquiv.symm.trans ((Equiv.prodCongr (Equiv.refl _) finProdFinEquiv.symm).trans
    (Equiv.prodAssoc _ _ _).symm)

theorem arthurTensor_apply {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h) (a b : ℕ+)
    (t : ASource nonarchimedean (weilSubgroup F E)) (i j : Fin h) (q q' : Fin (a * b)) :
    (arthurTensor τ a b t).val (finProdFinEquiv (i, q)) (finProdFinEquiv (j, q')) =
      (τ.val (t.1.1, 1)).val i j *
        (GlobalGL.arthurEntry a t.1.2 (finProdFinEquiv.symm q).1 (finProdFinEquiv.symm q').1 *
          GlobalGL.arthurEntry b t.2 (finProdFinEquiv.symm q).2 (finProdFinEquiv.symm q').2) := by
  change (tensorGL (_, tensorGL (_, _))).val _ _ = _
  rw [tensorGL_apply, tensorGL_apply]
  simp [GlobalGL.arthurHom_apply]

theorem arthurBlock_eq {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h) (a b : ℕ+) :
    arthurBlock τ a b = fun t =>
      Matrix.reindex (arthurIndex h a b) (arthurIndex h a b) (arthurTensor τ a b t).val := by
  funext t x y
  change arthurBlock τ a b t x y =
    (arthurTensor τ a b t).val ((arthurIndex h a b).symm x) ((arthurIndex h a b).symm y)
  change _ = (tensorGL (_, tensorGL (_, _))).val _ _
  rw [tensorGL_apply, tensorGL_apply]
  simp [arthurIndex, arthurBlock, GlobalGL.arthurHom_apply, mul_assoc]

/-- The parity of a tensor block `τ ⊠ S_a ⊠ S_b` with trivial Deligne part in `τ`. -/
theorem hasParity_arthurBlock (D : ConjugationData (weilSubgroup F E)) {h : ℕ}
    (τ : LRep nonarchimedean (weilSubgroup F E) h) (hτ : ∀ y : SL₂, τ.val (1, y) = 1)
    {η : ℂ} (hp : HasParity D (wdWeil (artinNorm F E) τ) η) (a b : ℕ+) {n : ℕ}
    (A : ARep nonarchimedean (weilSubgroup F E) n)
    (hA : SimConj (fun t => (A.val t).val) (arthurBlock τ a b)) :
    HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) A.val
      (η * ((-1) ^ ((a : ℕ) - 1) * (-1) ^ ((b : ℕ) - 1))) := by
  rw [wdWeil_eq_comp τ hτ] at hp
  have h₁ : HasParity ((D.prodTrivial SL₂).prodTrivial SL₂)
      ((τ.val.comp ((MonoidHom.id _).prod 1)).comp
        ((MonoidHom.fst _ _).comp (MonoidHom.fst _ _))) η :=
    hp.pullback _ 1 (fun _ => rfl) (map_one _) (fun _ => Commute.one_left _)
      (by rw [one_mul, one_mul]; rfl)
  have h₂ : HasParity ((D.prodTrivial SL₂).prodTrivial SL₂)
      ((GlobalGL.arthurHom a).comp ((MonoidHom.snd _ _).comp (MonoidHom.fst _ _)))
      ((-1) ^ ((a : ℕ) - 1)) :=
    (GlobalGL.arthurHom_hasParity a).pullback _ 1 (fun _ => rfl) (map_one _)
      (fun _ => Commute.one_left _) (by rw [one_mul, one_mul]; rfl)
  have h₃ : HasParity ((D.prodTrivial SL₂).prodTrivial SL₂)
      ((GlobalGL.arthurHom b).comp (MonoidHom.snd _ _)) ((-1) ^ ((b : ℕ) - 1)) :=
    (GlobalGL.arthurHom_hasParity b).pullback _ 1 (fun _ => rfl) (map_one _)
      (fun _ => Commute.one_left _) (by rw [one_mul, one_mul]; rfl)
  have hσ : HasParity ((D.prodTrivial SL₂).prodTrivial SL₂) (arthurTensor τ a b)
      (η * ((-1) ^ ((a : ℕ) - 1) * (-1) ^ ((b : ℕ) - 1))) :=
    HasParity.tensor h₁ (HasParity.tensor h₂ h₃ parityMatrix) parityMatrix
  rw [arthurBlock_eq] at hA
  obtain ⟨e⟩ := equiv_of_simConj (ρ := A.val) (σ := arthurTensor τ a b)
    (hA.trans (SimConj.of_reindex _ (fun t => (arthurTensor τ a b t).val)))
  exact HasParity.pull e hσ

/-- The duality `MixedRank.dual` inverts the half-integral twists. -/
theorem dual_halfTwist (lift : Option (QuadraticWeilLift F E))
    (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) (k : ℤ) :
    MixedRank.dual lift (twistBasisEquiv ((artinNorm F E).halfCharacter ^ k) b) =
      twistBasisEquiv ((artinNorm F E).halfCharacter ^ (-k)) (MixedRank.dual lift b) := by
  cases lift with
  | none =>
    change dualBasisEquiv _ = twistBasisEquiv _ (dualBasisEquiv b)
    rw [dualBasisEquiv_twistBasisEquiv]
    exact congrArg (fun χ => twistBasisEquiv χ (dualBasisEquiv b))
      (zpow_neg ((artinNorm F E).halfCharacter) k).symm
  | some s => exact s.conjugateDual_halfTwist b k

/-- The Weil classes of the weights of a block of length `d` over a self-dual class, in
descending order. -/
def weightString (lift : Option (QuadraticWeilLift F E))
    (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) (hb : MixedRank.dual lift b = b) (d : ℕ) :
    Packet.WeightString (MixedRank.dual lift) d where
  entry j := twistBasisEquiv ((artinNorm F E).halfCharacter ^ ((d : ℤ) - 1 - 2 * j.val)) b
  reverse j := by
    rw [dual_halfTwist, hb]
    have he : -((d : ℤ) - 1 - 2 * j.val) = (d : ℤ) - 1 - 2 * j.rev.val := by
      rw [Fin.val_rev]; omega
    rw [he]

/-- The middle weight of an odd string is the base class. -/
theorem weightString_middle (lift : Option (QuadraticWeilLift F E))
    (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) (hb : MixedRank.dual lift b = b) (d : ℕ)
    (hd : ¬Even d) : (weightString lift b hb d).middle = {b} := by
  rw [Packet.WeightString.middle, dite_eq_right hd]
  have he : (d : ℤ) - 1 - 2 * (↑(d / 2) : ℤ) = 0 := by rw [Nat.even_iff] at hd; omega
  simp only [weightString, he, zpow_zero, twistBasisEquiv_one, Equiv.refl_apply]

/-- Equivalent matrix representations have the same constituents. -/
theorem matrixConstituents_eq_of_equiv {G : Type*} [Group G] [TopologicalSpace G] {N M : ℕ}
    {ρ : G →* ComplexGL N} {σ : G →* ComplexGL M}
    (e : FiniteRepresentation.Equiv (matrixObject ρ) (matrixObject σ)) :
    matrixConstituents ρ = matrixConstituents σ := by
  by_cases hρ : (matrixObject ρ).IsContinuous
  · have hσ : (matrixObject σ).IsContinuous :=
      Langlands.Weil.IsomorphismInvariance.continuous_of_equiv e hρ
    simp only [matrixConstituents, hρ, hσ, ↓reduceDIte]
    exact weilConstituents_equiv e
  · have hσ : ¬ (matrixObject σ).IsContinuous := fun hσ =>
      hρ (Langlands.Weil.IsomorphismInvariance.continuous_of_equiv e.symm hσ)
    simp only [matrixConstituents, hρ, hσ, ↓reduceDIte]

/-- The Weil classes of the weights of a block of length `d` over `b`. -/
def weightClasses (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) (d : ℕ) :
    Multiset (IrreducibleBasis.{u,0} (weilSubgroup F E)) :=
  ∑ r : Fin d, {twistBasisEquiv ((artinNorm F E).halfCharacter ^ ((d : ℤ) - 1 - 2 * r.val)) b}

theorem weightString_classes (lift : Option (QuadraticWeilLift F E))
    (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) (hb : MixedRank.dual lift b = b) (d : ℕ) :
    (weightString lift b hb d).classes = weightClasses b d := rfl

theorem weightClasses_eq_range (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) (d : ℕ) :
    weightClasses b d = ∑ r ∈ Finset.range d,
      singleton (twistBasisEquiv ((artinNorm F E).halfCharacter ^ ((d : ℤ) - 1 - 2 * (r : ℤ))) b) :=
  Fin.sum_univ_eq_sum_range (fun r : ℕ => (singleton (twistBasisEquiv
    ((artinNorm F E).halfCharacter ^ ((d : ℤ) - 1 - 2 * (r : ℤ))) b) : Multiset _)) d

/-- The weights of `S_a ⊠ S_2` on the norm diagonal are those of `S_(a+1)` and `S_(a-1)`. -/
theorem weightClasses_two (b : IrreducibleBasis.{u,0} (weilSubgroup F E)) (a : ℕ+) :
    (∑ r : Fin a, ∑ s : Fin 2, (singleton (twistBasisEquiv ((artinNorm F E).halfCharacter ^
      (((a : ℕ) : ℤ) - 1 - 2 * r.val) * (artinNorm F E).halfCharacter ^
        ((2 : ℤ) - 1 - 2 * s.val)) b) : Multiset _)) =
      weightClasses b (a + 1) + weightClasses b (a - 1) := by
  let f : ℕ → Multiset (IrreducibleBasis.{u,0} (weilSubgroup F E)) := fun r =>
    {twistBasisEquiv ((artinNorm F E).halfCharacter ^ (((a : ℕ) : ℤ) - 2 * (r : ℤ))) b}
  have hl : (∑ r : Fin a, ∑ s : Fin 2, (singleton (twistBasisEquiv ((artinNorm F E).halfCharacter ^
      (((a : ℕ) : ℤ) - 1 - 2 * r.val) * (artinNorm F E).halfCharacter ^
        ((2 : ℤ) - 1 - 2 * s.val)) b) : Multiset _)) =
      ∑ r ∈ Finset.range a, f r + ∑ r ∈ Finset.range a, f (r + 1) := by
    rw [← Finset.sum_add_distrib, ← Fin.sum_univ_eq_sum_range (fun r => f r + f (r + 1))]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Fin.sum_univ_two]
    simp only [f, ← zpow_add]
    congr 4 <;> simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one] <;> push_cast <;>
      ring_nf
  obtain ⟨k, hk⟩ : ∃ k, (a : ℕ) = k + 1 := ⟨(a : ℕ) - 1, by have := a.pos; omega⟩
  have h1 : weightClasses b (a + 1) = ∑ r ∈ Finset.range (a + 1), f r := by
    rw [weightClasses_eq_range]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [f]
    congr 3
    push_cast
    ring_nf
  have h2 : weightClasses b (a - 1) = ∑ r ∈ Finset.range k, f (r + 1) := by
    rw [weightClasses_eq_range, show (a : ℕ) - 1 = k by omega]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [f]
    congr 3
    rw [hk]
    push_cast
    ring_nf
  rw [hl, h1, h2, Finset.sum_range_succ, hk, Finset.sum_range_succ (fun r => f (r + 1))]
  abel

/-- The diagonal constituents of a tensor block `τ ⊠ S_a ⊠ S_2`. -/
theorem mixed_classes {h : ℕ} (τ : LRep nonarchimedean (weilSubgroup F E) h)
    (hτ : ∀ y : SL₂, τ.val (1, y) = 1) {b₀ : IrreducibleBasis.{u,0} (weilSubgroup F E)}
    (hc : matrixConstituents (wdWeil (artinNorm F E) τ) = {b₀}) (a : ℕ+) {n : ℕ}
    (A : ARep nonarchimedean (weilSubgroup F E) n)
    (hA : SimConj (fun t => (A.val t).val) (arthurBlock τ a 2)) :
    infinitesimalClasses (aClassOf A) = weightClasses b₀ (a + 1) + weightClasses b₀ (a - 1) := by
  let ν := artinNorm F E
  let δ : weilSubgroup F E →* ASource nonarchimedean (weilSubgroup F E) :=
    ((MonoidHom.id _).prod ν.diagonal).prod ν.diagonal
  let σ := (arthurTensor τ a 2).comp δ
  have hs : SimConj (fun w => (diagonalWeil A ν w).val) (fun w => (σ w).val) := by
    rw [arthurBlock_eq] at hA
    obtain ⟨e, P, hP⟩ := hA.trans (SimConj.of_reindex _ (fun t => (arthurTensor τ a 2 t).val))
    exact ⟨e, P, fun w => hP (δ w)⟩
  obtain ⟨eq⟩ := equiv_of_simConj hs
  have hcont : (matrixObject σ).IsContinuous :=
    Langlands.Weil.IsomorphismInvariance.continuous_of_equiv eq (diagonalWeil_continuous ν A)
  change matrixConstituents (diagonalWeil A ν) = _
  rw [matrixConstituents_eq_of_equiv eq]
  have hρc := continuous_of_constituents hc
  let ξ : Fin ((a : ℕ) * ((2 : ℕ+) : ℕ)) → weilSubgroup F E →ₜ* ℂˣ := fun q =>
    ν.arthurWeight a (finProdFinEquiv.symm q).1 * ν.arthurWeight 2 (finProdFinEquiv.symm q).2
  have hξ : ∀ x y, ξ (finProdFinEquiv (x, y)) = ν.arthurWeight a x * ν.arthurWeight 2 y :=
    fun x y => by simp only [ξ, Equiv.symm_apply_apply]
  have hT := matrixConstituents_tensor (m := h) (n := (a : ℕ) * ((2 : ℕ+) : ℕ)) σ
    (wdWeil ν τ) ξ hcont hρc (by
      intro w i j r s
      rw [show σ w = arthurTensor τ a 2 (δ w) from rfl, arthurTensor_apply, wdWeil_eq_comp τ hτ]
      change (τ.val (w, 1)).val i j * _ = (τ.val (w, 1)).val i j * _
      congr 1
      rw [show (δ w).1.2 = ν.diagonal w from rfl, show (δ w).2 = ν.diagonal w from rfl,
        arthurEntry_diagonal, arthurEntry_diagonal]
      obtain ⟨⟨r₁, r₂⟩, rfl⟩ := finProdFinEquiv.surjective r
      obtain ⟨⟨s₁, s₂⟩, rfl⟩ := finProdFinEquiv.surjective s
      simp only [Equiv.symm_apply_apply, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
      rw [hξ]
      by_cases h₁ : r₁ = s₁
      · subst h₁
        fin_cases r₂ <;> fin_cases s₂ <;> simp
      · simp [h₁])
  rw [hT, hc]
  simp only [Multiset.map_singleton]
  rw [← weightClasses_two b₀ a]
  exact (finProdFinEquiv.symm.sum_comp (fun p : Fin a × Fin (2 : ℕ+) =>
    (singleton (twistBasisEquiv (ν.arthurWeight a p.1 * ν.arthurWeight 2 p.2) b₀) :
      Multiset _))).trans (Fintype.sum_prod_type _)

end MixedHattedMembers

end Langlands.Endoscopy.CoTempered
