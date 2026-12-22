import Langlands.Endoscopy.Weighted.InvariantWeightPairing
import Langlands.Endoscopy.Weighted.ContractedAdNilpotence
import Langlands.Endoscopy.Weighted.WaldspurgerCorootLength
import Langlands.GroupScheme.Reductive.SplitKillingForm
import Langlands.GroupScheme.Lie.AdRangeBaseChange

/-! # The Killing form pairs opposite nonzero cocharacter weights

`invariantWeightPairing` proves `InvariantWeightPairingStatement` with the Killing form `κ` of
`Lie(G)(k)`. A vector `a` of `ν`-weight `w ≠ 0` orthogonal to weight `-w` is orthogonal to every
weight (`killingForm_eq_zero_of_mem_weightSpace`), hence to all of `Lie(G)(k)`. Over an
algebraic closure `K`, its image is still a vector of weight `w`, orthogonal to `Lie(G_K)`
(`killingForm_kernelFieldExtension_eq_zero`), and the base-changed cocharacter factors through a
split maximal torus. The image lies in the sum of the root spaces of the roots of pairing `w`.
Each root space is a line that pairs nontrivially with the opposite one, because the coroot square
lengths do not vanish under `WaldspurgerGood`, so the image vanishes
(`eq_zero_of_mem_weightSpace_of_killingForm_eq_zero`).
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie TensorProduct

namespace Langlands.Endoscopy.Weighted.GradedNilpotent

namespace InvariantWeightPairingProof

open Langlands.GroupScheme.Lie LieAlgebra

section LieAlgebra

variable {K L : Type*} [Field K] [LieRing L] [LieAlgebra K L] [FiniteDimensional K L]
  {Λ : Type*} [AddCommGroup Λ] [DecidableEq Λ] {V : Λ → Submodule K L}

/-- In a bracket-additive decomposition `L = ⨁ V a`, let `S` be a set of indices whose pieces
are lines `V a` pairing nontrivially with `V (-a)` under the Killing form. A vector of
`⨆ a ∈ S, V a` in the radical of the Killing form is zero. -/
theorem eq_zero_of_mem_iSup_of_killingForm_eq_zero (hV : DirectSum.IsInternal V)
    (hlie : ∀ {a b : Λ} {x y : L}, x ∈ V a → y ∈ V b → ⁅x, y⁆ ∈ V (a + b))
    (S : Set Λ) (hrank : ∀ a ∈ S, Module.finrank K (V a) = 1)
    (hpair : ∀ a ∈ S, ∃ e ∈ V a, ∃ f ∈ V (-a), killingForm K L e f ≠ 0)
    {x : L} (hx : x ∈ ⨆ (a : Λ) (_ : a ∈ S), V a) (hrad : ∀ y, killingForm K L x y = 0) :
    x = 0 := by
  classical
  -- a vector of a line `V a`, `a ∈ S`, orthogonal to `V (-a)` vanishes
  have hline : ∀ a ∈ S, ∀ z ∈ V a, (∀ f ∈ V (-a), killingForm K L z f = 0) → z = 0 := by
    intro a ha z hz hzf
    obtain ⟨e, he, f, hf, hef⟩ := hpair a ha
    have he0 : (⟨e, he⟩ : V a) ≠ 0 := by
      intro h
      apply hef
      have : e = 0 := congrArg Subtype.val h
      rw [this, map_zero, LinearMap.zero_apply]
    obtain ⟨c, hc⟩ := exists_smul_eq_of_finrank_eq_one (hrank a ha) he0 ⟨z, hz⟩
    have hcz : c • e = z := congrArg Subtype.val hc
    have h1 := hzf f hf
    rw [← hcz, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
    rw [← hcz, (mul_eq_zero.mp h1).resolve_right hef, zero_smul]
  obtain ⟨g, hg, hgx⟩ :=
    (Submodule.mem_iSup_iff_exists_finsupp (fun a => ⨆ (_ : a ∈ S), V a) x).mp hx
  have hgV : ∀ b, g b ∈ V b := fun b =>
    (iSup_le fun _ => le_rfl : (⨆ (_ : b ∈ S), V b) ≤ V b) (hg b)
  have hgS : ∀ b, b ∉ S → g b = 0 := by
    intro b hb
    have h := hg b
    simp only [hb, iSup_false, Submodule.mem_bot] at h
    exact h
  -- the components of `x` vanish
  have hcomp : ∀ a ∈ S, g a = 0 := by
    intro a ha
    apply hline a ha (g a) (hgV a)
    intro f hf
    have hsum : killingForm K L x f = killingForm K L (g a) f := by
      rw [← hgx, Finsupp.sum, map_sum, LinearMap.sum_apply]
      refine Finset.sum_eq_single a (fun b _ hb => ?_) (fun ha' => ?_)
      · refine Langlands.Algebra.WeightKilling.killingForm_eq_zero_of_add_ne_zero hV hlie
          (hgV b) hf ?_
        intro h
        apply hb
        rw [← sub_eq_add_neg] at h
        exact sub_eq_zero.mp h
      · rw [Finsupp.notMem_support_iff.mp ha', map_zero, LinearMap.zero_apply]
    rw [← hsum]
    exact hrad f
  rw [← hgx, Finsupp.sum]
  refine Finset.sum_eq_zero fun b _ => ?_
  by_cases hb : b ∈ S
  · exact hcomp b hb
  · exact hgS b hb

end LieAlgebra

section Field

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

set_option maxHeartbeats 1000000 in
/-- A vector of `ν`-weight `w` that is Killing-orthogonal to the weight `-w` is
Killing-orthogonal to the whole Lie algebra: the Killing form pairs the weights `w` and `v`
trivially unless `w + v = 0`. -/
theorem killingForm_eq_zero_of_mem_weightSpace
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {w : ℤ} {a : Additive (lieKernel G k)}
    (ha : a ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) w))
    (horth : ∀ b ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) (-w)),
      killingForm k _ a b = 0)
    (y : Additive (lieKernel G k)) : killingForm k _ a y = 0 := by
  classical
  have hV := isInternal_weightSpace_of_isSplitTorus k G (Gm (Spec (CommRingCat.of k)))
    isSplitTorus_gm ν
  have htop : y ∈ iSup (weightSpace ν) := by
    rw [hV.submodule_iSup_eq_top]
    exact Submodule.mem_top
  obtain ⟨g, hg, hgy⟩ := (Submodule.mem_iSup_iff_exists_finsupp _ y).mp htop
  rw [← hgy, Finsupp.sum, map_sum]
  refine Finset.sum_eq_zero fun χ _ => ?_
  by_cases hχ : Gm.powerHom (Spec (CommRingCat.of k)) w + χ = 0
  · have hχ' : χ = Gm.powerHom (Spec (CommRingCat.of k)) (-w) := by
      rw [map_neg]
      exact eq_neg_of_add_eq_zero_right hχ
    exact horth _ (hχ' ▸ hg χ)
  · exact Langlands.Algebra.WeightKilling.killingForm_eq_zero_of_add_ne_zero hV
      (fun hx hy => lie_mem_weightSpace_add ν hx hy) ha (hg χ) hχ

set_option maxHeartbeats 1000000 in
/-- Over a split maximal torus `i` of a connected reductive group with a root datum `P` whose
coroot square lengths do not vanish in the field, a vector of weight `w ≠ 0` for a cocharacter
`lam` of the torus that lies in the radical of the Killing form is zero. -/
theorem eq_zero_of_mem_weightSpace_of_killingForm_eq_zero (hG : IsConnectedReductive G)
    {T : CommGroupScheme (Spec (CommRingCat.of k))} (hT : IsSplitTorus T.toGrp)
    (i : T.toGrp ⟶ G) (hi : IsMaximalTorus i) {J : Type u} [Fintype J]
    (P : RootDatum J (characterLattice T) (cocharacterLattice T)) (hP : IsRootDatumOf i P)
    (hp : ∀ r : J, ((P.CorootForm (P.coroot r) (P.coroot r) : ℤ) : k) ≠ 0)
    (lam : cocharacterLattice T) {w : ℤ} (hw : w ≠ 0) {x : Additive (lieKernel G k)}
    (hx : x ∈ weightSpace (CommGroupScheme.groupHom lam ≫ i)
      (Gm.powerHom (Spec (CommRingCat.of k)) w))
    (hrad : ∀ y, killingForm k _ x y = 0) : x = 0 := by
  classical
  refine eq_zero_of_mem_iSup_of_killingForm_eq_zero
    (isInternal_weightSpace_of_isSplitTorus k G T hT i)
    (fun hx hy => lie_mem_weightSpace_add i hx hy) {χ | χ ∈ roots i} ?_ ?_ ?_ hrad
  · intro χ hχ
    change χ ∈ roots i at hχ
    rw [← hP.2.1] at hχ
    obtain ⟨j, rfl⟩ := hχ
    exact SplitKillingForm.finrank_weightSpace_root hG hT i hi P hP j
  · intro χ hχ
    change χ ∈ roots i at hχ
    rw [← hP.2.1] at hχ
    obtain ⟨j, rfl⟩ := hχ
    obtain ⟨e, he, f, hf, hef⟩ := SplitKillingForm.exists_rootPair hG hT i hi P hP j
    refine ⟨e, he, f, hf, fun h0 => hp j ?_⟩
    rw [← SplitKillingForm.killingForm_corootVector_self hG hT i hi P hP j,
      SplitKillingForm.killingForm_corootVector_eq_two_mul hP hf hef, h0, mul_zero]
  · rw [weightSpace_cocharacter_eq_iSup hT i lam w] at hx
    refine (iSup₂_le fun χ hχ => ?_ : (⨆ (χ : characterLattice T)
      (_ : latticePairing T χ lam = w), weightSpace i χ) ≤ _) hx
    by_cases hV : weightSpace i χ = ⊥
    · rw [hV]
      exact bot_le
    · have hχ0 : χ ≠ 0 := by
        rintro rfl
        rw [map_zero, LinearMap.zero_apply] at hχ
        exact hw hχ.symm
      exact le_iSup₂_of_le (f := fun (χ : characterLattice T) (_ : χ ∈ {χ | χ ∈ roots i}) =>
        weightSpace i χ) χ (show χ ∈ roots i from ⟨hχ0, hV⟩) le_rfl

end Field

section BaseChange

variable {k K : Type u} [Field k] [Field K] [Algebra k K]

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangedAffine {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

set_option synthInstance.maxHeartbeats 200000 in
private local instance baseChangedFiniteType {G : GroupScheme (Spec (CommRingCat.of k))}
    [LocallyOfFiniteType G.X.hom] :
    LocallyOfFiniteType ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change LocallyOfFiniteType
    (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- Extension of scalars carries the `ν`-weight space of weight `m` into the weight space of
weight `m` of the base-changed cocharacter. -/
theorem kernelFieldExtension_mem_weightSpace {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (ν : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G) {m : ℤ} {x : Additive (lieKernel G k)}
    (hx : x ∈ weightSpace ν (Gm.powerHom (Spec (CommRingCat.of k)) m)) :
    (Lie.kernelFieldExtension (K := K) G).toAdditive x ∈
      weightSpace (Dynamic.baseChangeCocharacter (algebraBaseMap k K) ν)
        (Gm.powerHom (Spec (CommRingCat.of K)) m) := by
  have h := Langlands.GroupScheme.weightSpace_baseChange_mem (K := K) G ν
    (Gm.powerHom (Spec (CommRingCat.of k)) m) hx
  rw [Lie.schemeScalarExtension_one_tmul] at h
  have h2 := weightSpace_le_comp (Gm.commBaseChangeIso (algebraBaseMap k K)).inv
    ((GroupScheme.baseChange (algebraBaseMap k K)).map ν) _ h
  have hχ : (Gm.commBaseChangeIso (algebraBaseMap k K)).inv ≫
      characterLattice.baseChange (algebraBaseMap k K) _
        (Gm.powerHom (Spec (CommRingCat.of k)) m) =
      Gm.powerHom (Spec (CommRingCat.of K)) m := by
    apply (gmEndEquiv K).injective
    have h3 := gmEndEquiv_baseChange (algebraBaseMap k K)
      (Gm.powerHom (Spec (CommRingCat.of k)) m)
    refine h3.trans ?_
    rw [Gm.powerHom_apply, Gm.powerHom_apply, gmEndEquiv_zsmul_id, gmEndEquiv_zsmul_id]
  rw [hχ] at h2
  exact h2

/-- If `a` lies in the radical of the Killing form of `Lie(G)(k)`, its extension of scalars lies
in the radical of the Killing form of `Lie(G_K)(K)`: through `K ⊗ Lie(G) ≅ Lie(G_K)`, the
Killing form of `Lie(G_K)` is the extension of scalars of that of `Lie(G)`. -/
theorem killingForm_kernelFieldExtension_eq_zero {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {a : Additive (lieKernel G k)}
    (ha : ∀ y, killingForm k _ a y = 0)
    (y : Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) K)) :
    killingForm K _ ((Lie.kernelFieldExtension (K := K) G).toAdditive a) y = 0 := by
  let e := AdBaseChange.baseChangeLieEquiv (k := k) K (G := G)
  obtain ⟨t, rfl⟩ : ∃ t, e t = y := ⟨e.symm y, e.apply_symm_apply y⟩
  have hae : (Lie.kernelFieldExtension (K := K) G).toAdditive a = e ((1 : K) ⊗ₜ[k] a) :=
    (AdBaseChange.baseChangeVector_eq_kernelFieldExtension K a).symm
  rw [hae, LieAlgebra.killingForm_of_equiv_apply]
  change LieModule.traceForm K (K ⊗[k] Additive (lieKernel G k))
    (K ⊗[k] Additive (lieKernel G k)) ((1 : K) ⊗ₜ[k] a) t = 0
  rw [LieModule.traceForm_baseChange]
  induction t using TensorProduct.inductionOn with
  | tmul c z =>
    rw [LinearMap.BilinForm.baseChange_tmul]
    have h := ha z
    change LieModule.traceForm k _ _ a z = 0 at h
    rw [h, zero_smul]
  | add s t hs ht => rw [map_add, hs, ht, add_zero]

end BaseChange

end InvariantWeightPairingProof

open InvariantWeightPairingProof

set_option maxHeartbeats 1000000 in
set_option maxRecDepth 8192 in
/-- **The Killing form pairs opposite nonzero cocharacter weights** at the primes of
`WaldspurgerGood`. -/
theorem invariantWeightPairing : InvariantWeightPairingStatement.{u} := by
  intro k _ G _ hG N hN hrank
  have : Smooth G.X.hom := hG.smooth
  have : LocallyOfFiniteType G.X.hom := inferInstance
  refine ⟨killingForm k _, fun a b => LieModule.traceForm_comm k _ _ a b,
    fun x a b => LieModule.traceForm_apply_lie_apply' k _ _ x a b, ?_⟩
  intro ν w hw a ha horth
  let K := AlgebraicClosure k
  have hGK : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) :=
    hG.baseChange_toAlgebraicClosure
  have hrad := killingForm_eq_zero_of_mem_weightSpace ν ha horth
  have haK := kernelFieldExtension_mem_weightSpace (K := K) ν ha
  have hradK := killingForm_kernelFieldExtension_eq_zero (K := K) hrad
  have : IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom :=
    hGK.isAffineHom
  have : Smooth ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := hGK.smooth
  obtain ⟨A, i, hA, ν', hν', -⟩ :=
    exists_maximalSplitTorus_through_cocharacter (Dynamic.baseChangeCocharacter (algebraBaseMap k K) ν)
  have hmax := hA.isMaximalTorus (toriAreSplit_of_isSepClosed K)
  obtain ⟨J, hJ, P, hP, hred⟩ := rootDatumExistence K _ hGK A hA.1.1 i hmax
  have : Fintype J := Fintype.ofFinite J
  obtain ⟨I, hI, ⟨e⟩⟩ := hA.1.1
  have := hI
  have hcard : (Nat.card I : ℕ∞) ≤ N := (hA.1.card_le_splitRank I e).trans hrank
  have hn : Nat.card I ≤ N := by exact_mod_cast hcard
  let eC : A ≅ splitTorus.commGroupScheme (Spec (CommRingCat.of K)) I :=
    { hom := Additive.ofMul e.hom
      inv := Additive.ofMul e.inv
      hom_inv_id := congrArg Additive.ofMul e.hom_inv_id
      inv_hom_id := congrArg Additive.ofMul e.inv_hom_id }
  let eL : characterLattice A ≃+ (I → ℤ) :=
    (characterLattice.congr eC).trans (splitTorus.characterLatticeEquiv K I)
  let f : characterLattice A ≃ₗ[ℤ] (Fin (Nat.card I) → ℤ) :=
    eL.toIntLinearEquiv.trans (LinearEquiv.funCongrLeft ℤ ℤ (Finite.equivFin I).symm)
  have : Module.Free ℤ (characterLattice A) := Module.Free.of_equiv f.symm
  have : Module.Finite ℤ (characterLattice A) := Module.Finite.equiv f.symm
  have hrk : Module.finrank ℤ (characterLattice A) ≤ N := by
    rw [f.finrank_eq, Module.finrank_fin_fun]
    exact hn
  have hchar : ringChar k = ringChar K := Algebra.ringChar_eq k K
  rw [hchar] at hN
  have hp := fun r => WaldspurgerCorootLength.intCast_corootForm_coroot_ne_zero hN P hrk r
  have hxK : (Lie.kernelFieldExtension (K := K) G).toAdditive a ∈
      weightSpace (CommGroupScheme.groupHom (Additive.ofMul ν') ≫ i)
        (Gm.powerHom (Spec (CommRingCat.of K)) w) := by
    change _ ∈ weightSpace (ν' ≫ i) _
    rw [hν']
    exact haK
  have h0 := eq_zero_of_mem_weightSpace_of_killingForm_eq_zero hGK hA.1.1 i hmax P hP hp
    (Additive.ofMul ν') hw hxK hradK
  rw [← map_zero (Lie.kernelFieldExtension (K := K) G).toAdditive] at h0
  exact Lie.kernelFieldExtension_injective (K := K) G h0

end Langlands.Endoscopy.Weighted.GradedNilpotent

end
