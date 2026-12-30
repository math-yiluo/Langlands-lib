import Langlands.Endoscopy.TransferFactor.WeilInnerIndependenceProof

/-! # Comparing three Tate–Nakayama values on a common torus -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Rigid
open Langlands.GroupScheme.TorusPointsTensorGalois Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Weil.Inner

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {S T U V R : CommGroupScheme (Spec (CommRingCat.of F))}

private theorem descend_point_map (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp)
    (A : Set (affinePoints S.toGrp (CommAlgCat.of F K))) (hV : IsTorus V.toGrp)
    (p : S ⟶ V) (e : Module.Dual ℤ (pointAnnihilator S A) ≃+ Ylat F K V)
    (hp : ∀ ν : Ylat F K S, latticeMap p ν = e (characterRestriction S (pointAnnihilator S A) ν))
    (f : S ⟶ T) (hf : ∀ x ∈ A, pts K f x = 1) :
    ∃ m : V ⟶ T, p ≫ m = f := by
  obtain ⟨b, hb⟩ := exists_baseChange_lift_of_pointQuotient S hS A hV p e hp hT
    ((CommGroupScheme.baseChange (algebraBaseMap F K)).map f) (by
      intro x hx
      apply (basePointsEquiv F K T).injective
      rw [basePointsEquiv_map_baseChange, MulEquiv.apply_symm_apply, map_one]
      exact hf x hx)
  obtain ⟨n, hn, hs⟩ := exists_characterRestriction_eq_zsmul S hS (pointAnnihilator S A)
  let l : Ylat F K V →ₗ[ℤ] Ylat F K T := (Preadditive.rightComp _ b).toIntLinearMap
  have hpf (ν : Ylat F K S) : l (latticeMap p ν) = latticeMap f ν := by
    change (ν ≫ _) ≫ b = ν ≫ _
    rw [Category.assoc, hb]
  have hl : ∀ (σ : K ≃ₐ[F] K) (x : Ylat F K V),
      l (torusAction F K V σ x) = torusAction F K T σ (l x) := by
    intro σ x
    obtain ⟨ν, hν⟩ := hs (e.symm x)
    have hs' : latticeMap p ν = n • x := by rw [hp, hν, map_zsmul, e.apply_symm_apply]
    apply ylat_smul_injective (K := K) hT hn
    calc n • l (torusAction F K V σ x) = l (torusAction F K V σ (latticeMap p ν)) := by
          rw [hs', map_zsmul, map_zsmul]
      _ = torusAction F K T σ (latticeMap f ν) := by
          rw [torusAction_latticeMap, hpf, torusAction_latticeMap]
      _ = n • torusAction F K T σ (l x) := by rw [← hpf, hs', map_zsmul, map_zsmul]
  obtain ⟨m, hm⟩ := exists_hom_of_latticeMap hV hT l hl
  refine ⟨m, ?_⟩
  apply MultiplicativeTypeAbsoluteEquivalence.baseChange_map_injective K
  apply (AlgebraicFundamentalGroup.isSplitTorus_baseChange_of_isSepClosure (E := K) _
    hS).hom_ext_of_cocharacters_over_field
  intro ν
  have h1 := congrArg (fun g => g (latticeMap p ν)) hm
  rw [hpf, latticeMap_apply, latticeMap_apply, latticeMap_apply] at h1
  rw [Functor.map_comp, ← Category.assoc, h1]

/-- Quotient a torus by the common kernel of three homomorphisms. Each
cocharacter of the quotient lifts up to a positive multiple. -/
private theorem common_quotient (K : Type u) [Field K] [Algebra F K] [IsSepClosure F K]
    (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp)
    (hR : IsTorus R.toGrp) (f : S ⟶ T) (g : S ⟶ U) (j : S ⟶ R) :
    ∃ (V : CommGroupScheme (Spec (CommRingCat.of F))) (p : S ⟶ V)
      (a : V ⟶ T) (b : V ⟶ U) (c : V ⟶ R),
      IsTorus V.toGrp ∧ p ≫ a = f ∧ p ≫ b = g ∧ p ≫ c = j ∧
      (∀ x y, pts K f x = pts K f y → pts K g x = pts K g y → pts K j x = pts K j y →
        pts K p x = pts K p y) ∧
      ∀ z : Ylat F K V, ∃ (n : ℕ+) (ν : Ylat F K S), latticeMap p ν = (n : ℤ) • z := by
  let A := {x | pts K f x = 1 ∧ pts K g x = 1 ∧ pts K j x = 1}
  have hA (σ : K ≃ₐ[F] K) : ∀ x ∈ A, σ • x ∈ A := by
    rintro x ⟨hf, hg, hj⟩
    simp only [A, Set.mem_ofPred_eq, pts, affinePointsTarget_smul]
    unfold pts at hf hg hj
    simp only [hf, hg, hj, smul_one, and_self]
  obtain ⟨V, p, e, hV, -, hp, hker⟩ := exists_pointQuotient S hS A hA
  obtain ⟨a, ha⟩ := descend_point_map hS hT A hV p e hp f (fun _ hx => hx.1)
  obtain ⟨b, hb⟩ := descend_point_map hS hU A hV p e hp g (fun _ hx => hx.2.1)
  obtain ⟨c, hc⟩ := descend_point_map hS hR A hV p e hp j (fun _ hx => hx.2.2)
  refine ⟨V, p, a, b, c, hV, ha, hb, hc, ?_, ?_⟩
  · intro x y hf hg hj
    have he : x * y⁻¹ ∈ A := by
      simp only [A, Set.mem_ofPred_eq, map_mul, map_inv, hf, hg, hj, mul_inv_cancel, and_self]
    exact mul_inv_eq_one.mp (by rw [← map_inv, ← map_mul]; exact hker _ he)
  · intro z
    obtain ⟨n, hn, hs⟩ := exists_characterRestriction_eq_zsmul S hS (pointAnnihilator S A)
    obtain ⟨ν, hν⟩ := hs (e.symm z)
    have he : latticeMap p ν = n • z := by rw [hp, hν, map_zsmul, e.apply_symm_apply]
    refine ⟨⟨n.natAbs, Int.natAbs_pos.mpr hn⟩, ?_⟩
    change ∃ ν, latticeMap p ν = (n.natAbs : ℤ) • z
    rw [Int.natCast_natAbs]
    rcases le_total 0 n with h|h
    · exact ⟨ν, by rw [abs_of_nonneg h, he]⟩
    · exact ⟨-ν, by rw [abs_of_nonpos h, map_neg, he, neg_smul]⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The image of a cochain is a locally constant cocycle with a prescribed pairing. -/
def HasProjectedValue (x : (K ≃ₐ[F] K) → affinePoints S.toGrp (CommAlgCat.of F K))
    (f : S ⟶ T) (κ : fixedDual (torusAction F K T)) (v : ℂˣ) : Prop :=
  ∃ (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val), (∀ σ, pts K f (x σ) = z.val σ) ∧
      HasTorusValue F K T κ (lcClass z hz) v

private theorem projected_pullback (hV : IsTorus V.toGrp) (hT : IsTorus T.toGrp)
    (p : S ⟶ V) (a : V ⟶ T) (f : S ⟶ T) (ha : p ≫ a = f)
    {κ : fixedDual (torusAction F K T)} {κ' : fixedDual (torusAction F K V)}
    (hk : IsDualPullback F K a κ' κ)
    {x : (K ≃ₐ[F] K) → affinePoints S.toGrp (CommAlgCat.of F K)}
    {v : ℂˣ} (hv : HasProjectedValue x f κ v)
    (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints V.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val) (he : ∀ σ, z.val σ = pts K p (x σ)) :
    HasTorusValue F K V κ' (lcClass z hz) v := by
  obtain ⟨t, ht, htx, hv⟩ := hv
  obtain ⟨w, hw, -⟩ := existsUnique_hasTorusValue F K V hV κ' (lcClass z hz)
  have hmap : torusH1Map F K a (lcClass z hz) = lcClass t ht := by
    apply Subtype.ext
    apply Quotient.sound
    refine ⟨1, fun σ => ?_⟩
    change t.val σ = (1 : affinePoints T.toGrp (CommAlgCat.of F K))⁻¹ * pts K a (z.val σ) * σ • 1
    rw [inv_one, one_mul, smul_one, mul_one, he, ← pts_comp, ha, htx]
  have hv' := hasTorusValue_torusH1Map hV hT a hk hw
  rw [hmap] at hv'
  rw [(existsUnique_hasTorusValue F K T hT κ _).unique hv hv']
  exact hw

/-- Compare three projected values by testing the dual identity on all
cocharacters which lift after multiplication by a positive integer. -/
theorem projected_mul (hS : IsTorus S.toGrp) (hT : IsTorus T.toGrp)
    (hU : IsTorus U.toGrp) (hR : IsTorus R.toGrp)
    {f : S ⟶ T} {g : S ⟶ U} {j : S ⟶ R}
    {κ : fixedDual (torusAction F K T)} {κ₂ : fixedDual (torusAction F K U)}
    {ρ : fixedDual (torusAction F K R)}
    {x : (K ≃ₐ[F] K) → affinePoints S.toGrp (CommAlgCat.of F K)} {v w r : ℂˣ}
    (hv : HasProjectedValue x f κ v) (hw : HasProjectedValue x g κ₂ w)
    (hr : HasProjectedValue x j ρ r)
    (hdual : ∀ (n : ℕ+) (ν : Ylat F K S) (t : Ylat F K T) (u : Ylat F K U) (y : Ylat F K R),
      (n : ℤ) • t = latticeMap f ν → (n : ℤ) • u = latticeMap g ν → (n : ℤ) • y = latticeMap j ν →
      κ.val (ofAdd t) * κ₂.val (ofAdd u) = ρ.val (ofAdd y)) : v * w = r := by
  obtain ⟨V, p, a, b, c, hV, ha, hb, hc, hker, hl⟩ := common_quotient K hS hT hU hR f g j
  obtain ⟨κ', hκ⟩ := exists_isDualPullback a κ
  obtain ⟨κ₂', hκ₂⟩ := exists_isDualPullback b κ₂
  obtain ⟨ρ', hρ⟩ := exists_isDualPullback c ρ
  have hmul : κ' * κ₂' = ρ' := by
    apply Subtype.ext
    apply MonoidHom.ext
    intro z
    let m := z.toAdd
    obtain ⟨n, ν, hν⟩ := hl m
    change κ'.val (ofAdd m) * κ₂'.val (ofAdd m) = ρ'.val (ofAdd m)
    rw [hκ, hκ₂, hρ]
    apply hdual n ν <;> rw [← Preadditive.zsmul_comp, ← hν, latticeMap_apply, Category.assoc,
      ← Functor.map_comp] <;> first | rw [ha]; rfl | rw [hb]; rfl | rw [hc]; rfl
  have hz : ∃ (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints V.toGrp (CommAlgCat.of F K))),
      IsLocallyConstant z.val ∧ ∀ σ, z.val σ = pts K p (x σ) := by
    obtain ⟨s, hs, hsx, -⟩ := hv
    obtain ⟨t, ht, htx, -⟩ := hw
    obtain ⟨u, hu, hux, -⟩ := hr
    refine ⟨⟨fun σ => pts K p (x σ), ?_⟩, ?_, fun _ => rfl⟩
    · intro σ τ
      rw [← affinePointsTarget_smul, ← map_mul]
      apply hker <;> rw [map_mul, affinePointsTarget_smul]
      · rw [hsx, hsx, hsx, s.property]
      · rw [htx, htx, htx, t.property]
      · rw [hux, hux, hux, u.property]
    · apply (IsLocallyConstant.iff_eventually_eq _).mpr
      intro σ
      filter_upwards [hs.eventually_eq σ, ht.eventually_eq σ, hu.eventually_eq σ] with τ h₁ h₂ h₃
      apply hker
      · rwa [hsx, hsx]
      · rwa [htx, htx]
      · rwa [hux, hux]
  obtain ⟨z, hz, hx⟩ := hz
  have hv' := projected_pullback hV hT p a f ha hκ hv z hz hx
  have hw' := projected_pullback hV hU p b g hb hκ₂ hw z hz hx
  have hr' := projected_pullback hV hR p c j hc hρ hr z hz hx
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := torusDuality F K V hV
  rw [← (he _ _ _).mpr hv', ← (he _ _ _).mpr hw', ← (he _ _ _).mpr hr', ← hmul, map_mul, map_mul]
  rfl

section Three

variable {A B C : CommGroupScheme (Spec (CommRingCat.of F))}

/-- A pair of cochains yields a relative cocycle with the given value. -/
def PairValue (x : (K ≃ₐ[F] K) → affinePoints A.toGrp (CommAlgCat.of F K))
    (y : (K ≃ₐ[F] K) → affinePoints B.toGrp (CommAlgCat.of F K))
    (l : A ⟶ T) (r : B ⟶ T) (κ : fixedDual (torusAction F K T)) (v : ℂˣ) : Prop :=
  ∃ (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val), (∀ σ, z.val σ = (pts K l (x σ))⁻¹ * pts K r (y σ)) ∧
      HasTorusValue F K T κ (lcClass z hz) v

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
private theorem pts_pair (x : affinePoints A.toGrp (CommAlgCat.of F K))
    (y : affinePoints B.toGrp (CommAlgCat.of F K)) :
    ∃ t : affinePoints (CommGroupScheme.prod A B).toGrp (CommAlgCat.of F K),
      pts K (CommGroupScheme.prodFst A B) t = x ∧ pts K (CommGroupScheme.prodSnd A B) t = y := by
  refine ⟨pts K (CommGroupScheme.prodInl A B) x * pts K (CommGroupScheme.prodInr A B) y, ?_⟩
  simp only [map_mul, ← pts_comp, CommGroupScheme.prodInl_fst, CommGroupScheme.prodInr_fst,
    CommGroupScheme.prodInl_snd, CommGroupScheme.prodInr_snd]
  have hi {Y : CommGroupScheme (Spec (CommRingCat.of F))}
      (v : affinePoints Y.toGrp (CommAlgCat.of F K)) : pts K (𝟙 Y) v = v := by
    change v ≫ 𝟙 _ = _
    rw [Category.comp_id]
  simp only [hi, pts, affinePointsTarget_apply, comp_groupHom_zero, mul_one, one_mul, and_self]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [IsSepClosure F K] in
private theorem sub_lattice (a : S ⟶ A) (b : S ⟶ B) (l : A ⟶ T) (r : B ⟶ T)
    (ν : Ylat F K S) :
    latticeMap (b ≫ r - a ≫ l) ν = latticeMap r (latticeMap b ν) - latticeMap l (latticeMap a ν) := by
  simp only [latticeMap_apply, Functor.map_sub, Functor.map_comp, Preadditive.comp_sub, Category.assoc]

private theorem pair_projected {x : (K ≃ₐ[F] K) → affinePoints A.toGrp (CommAlgCat.of F K)}
    {y : (K ≃ₐ[F] K) → affinePoints B.toGrp (CommAlgCat.of F K)}
    {l : A ⟶ T} {r : B ⟶ T} {κ : fixedDual (torusAction F K T)} {v : ℂˣ}
    (hv : PairValue x y l r κ v)
    (z : (K ≃ₐ[F] K) → affinePoints S.toGrp (CommAlgCat.of F K))
    (a : S ⟶ A) (b : S ⟶ B) (ha : ∀ σ, pts K a (z σ) = x σ) (hb : ∀ σ, pts K b (z σ) = y σ) :
    HasProjectedValue z (b ≫ r - a ≫ l) κ v := by
  obtain ⟨t, ht, he, hw⟩ := hv
  refine ⟨t, ht, fun σ => ?_, hw⟩
  have hsub : pts K (b ≫ r - a ≫ l) (z σ) =
      pts K (b ≫ r) (z σ) * (pts K (a ≫ l) (z σ))⁻¹ :=
    (congrArg Additive.toMul ((evalPoint (z σ)).map_sub (b ≫ r) (a ≫ l))).trans (div_eq_mul_inv _ _)
  rw [hsub, pts_comp, pts_comp, hb, ha, he, mul_comm]

/-- Multiplication of relative pairings on a triple of cochains. The
condition tests cocharacters of the three quotients after clearing a
common denominator. -/
theorem pair_mul (hA : IsTorus A.toGrp) (hB : IsTorus B.toGrp) (hC : IsTorus C.toGrp)
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (hR : IsTorus R.toGrp)
    {l : A ⟶ T} {r : B ⟶ T} {l' : B ⟶ U} {r' : C ⟶ U} {l'' : A ⟶ R} {r'' : C ⟶ R}
    {κ : fixedDual (torusAction F K T)} {κ₂ : fixedDual (torusAction F K U)}
    {ρ : fixedDual (torusAction F K R)}
    {x : (K ≃ₐ[F] K) → affinePoints A.toGrp (CommAlgCat.of F K)}
    {y : (K ≃ₐ[F] K) → affinePoints B.toGrp (CommAlgCat.of F K)}
    {z : (K ≃ₐ[F] K) → affinePoints C.toGrp (CommAlgCat.of F K)} {v w s : ℂˣ}
    (hv : PairValue x y l r κ v) (hw : PairValue y z l' r' κ₂ w) (hs : PairValue x z l'' r'' ρ s)
    (hdual : ∀ (n : ℕ+) (a : Ylat F K A) (b : Ylat F K B) (c : Ylat F K C)
      (t : Ylat F K T) (u : Ylat F K U) (q : Ylat F K R),
      (n : ℤ) • t = latticeMap r b - latticeMap l a →
      (n : ℤ) • u = latticeMap r' c - latticeMap l' b →
      (n : ℤ) • q = latticeMap r'' c - latticeMap l'' a →
      κ.val (ofAdd t) * κ₂.val (ofAdd u) = ρ.val (ofAdd q)) : v * w = s := by
  let D := CommGroupScheme.prod A B
  let d := CommGroupScheme.prodFst D C
  let a := d ≫ CommGroupScheme.prodFst A B
  let b := d ≫ CommGroupScheme.prodSnd A B
  let c := CommGroupScheme.prodSnd D C
  choose t ht ht' using fun σ => pts_pair (x σ) (y σ)
  choose q hq hq' using fun σ => pts_pair (t σ) (z σ)
  have ha (σ) : pts K a (q σ) = x σ := by unfold a d D; rw [pts_comp, hq, ht]
  have hb (σ) : pts K b (q σ) = y σ := by unfold b d D; rw [pts_comp, hq, ht']
  refine projected_mul (IsTorus.tensor (IsTorus.tensor hA hB) hC) hT hU hR
    (pair_projected hv q a b ha hb) (pair_projected hw q b c hb hq')
    (pair_projected hs q a c ha hq') ?_
  intro n ν x₁ x₂ x₃
  rw [sub_lattice, sub_lattice, sub_lattice]
  exact hdual n _ _ _ x₁ x₂ x₃

end Three

end Langlands.Endoscopy.TransferFactor.Weil.Inner
