import Langlands.Endoscopy.TransferFactor.ArchInnerIndependenceProof
import Langlands.Endoscopy.TransferFactor.ArchQuasiSplitNonzero
import Langlands.Endoscopy.TransferFactor.WeilInnerTransitivityProof

/-! # Transitivity for three pairs at infinity -/

noncomputable section

section

set_option linter.unusedSectionVars false

open Langlands.Endoscopy.TransferFactor.Weil.Inner (pts pts_comp)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Rigid
open Langlands.GroupScheme.TorusPointsTensorGalois Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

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

variable [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))]

/-- The image of a cochain is a locally constant cocycle with a prescribed pairing. -/
def HasProjectedValue (x : (K ≃ₐ[F] K) → affinePoints S.toGrp (CommAlgCat.of F K))
    (f : S ⟶ T) (κ : fixedDual (torusAction F K T)) (v : ℂˣ) : Prop :=
  ∃ (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints T.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val), (∀ σ, pts K f (x σ) = z.val σ) ∧
      HasSignValue F K T κ (lcClass z hz) v

private theorem projected_pullback (hV : IsTorus V.toGrp) (hT : IsTorus T.toGrp)
    (p : S ⟶ V) (a : V ⟶ T) (f : S ⟶ T) (ha : p ≫ a = f)
    {κ : fixedDual (torusAction F K T)} {κ' : fixedDual (torusAction F K V)}
    (hk : IsDualPullback F K a κ' κ)
    {x : (K ≃ₐ[F] K) → affinePoints S.toGrp (CommAlgCat.of F K)}
    {v : ℂˣ} (hv : HasProjectedValue x f κ v)
    (z : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints V.toGrp (CommAlgCat.of F K)))
    (hz : IsLocallyConstant z.val) (he : ∀ σ, z.val σ = pts K p (x σ)) :
    HasSignValue F K V κ' (lcClass z hz) v := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  obtain ⟨t, ht, htx, hv⟩ := hv
  obtain ⟨w, hw, -⟩ := existsUnique_hasSignValue F K V hV κ' (lcClass z hz)
  have hmap : torusH1Map F K a (lcClass z hz) = lcClass t ht := by
    apply Subtype.ext
    apply Quotient.sound
    refine ⟨1, fun σ => ?_⟩
    change t.val σ = (1 : affinePoints T.toGrp (CommAlgCat.of F K))⁻¹ * pts K a (z.val σ) * σ • 1
    rw [inv_one, one_mul, smul_one, mul_one, he, ← pts_comp, ha, htx]
  have hv' := hasSignValue_torusH1Map F K _ _ a hk hw
  rw [hmap] at hv'
  rw [(existsUnique_hasSignValue F K T hT κ _).unique hv hv']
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
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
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
  obtain ⟨⟨-, -, -, e, he, -⟩, -⟩ := signDuality F K V hV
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
      HasSignValue F K T κ (lcClass z hz) v

omit [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K] in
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

omit [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K] in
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

end Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

end

section

set_option linter.unusedSectionVars false

open Langlands.Endoscopy.TransferFactor.Weil.Inner (pts sc)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

open Langlands.Endoscopy.Rigid
open Multiplicative

variable [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  {aL : W → ComplexGL L.n} {D : EndoscopicDatum L aL} {q : W →* (K ≃ₐ[F] K)}
  {G G' H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom G'.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
  {a₀ : AlgebraicFundamentalGroup.Choice F G} [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] {dsc : GaloisPinningData F K a₀.cover}
  {dG : GaloisPinningData F K G} {dH : GaloisPinningData F K H}
  {ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus}
  {pair : TorusPairingFamily F K W} {art : Subgroup W → W → Kˣ}
  {jH : PinnedDualTorus dH →* ComplexGL L.n} {s₀ sH : W → ComplexGL L.n}
  {ψ : affinePoints G' (CommAlgCat.of F K) ≃* affinePoints G (CommAlgCat.of F K)}
  {u u' : (K ≃ₐ[F] K) → affinePoints a₀.cover (CommAlgCat.of F K)}
  {γH γH' : affinePoints H (CommAlgCat.of F F)} {γG γG' : affinePoints G' (CommAlgCat.of F F)}
  {c c' b b' : QuasiSplitChoice F K L G H} {U V : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "B" => CommGroupScheme.baseChange (algebraBaseMap F K)

namespace Triangle

/-- In pinned coordinates the cocharacter is `y + n d`. Record the value
of the chosen dual element on the divided displacement `d`. -/
private def Coord (a₀ : AlgebraicFundamentalGroup.Choice F G)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (c : QuasiSplitChoice F K L G H) (e : dG.toSplitPinning.torus ≅ (B).obj c.torus)
    (ν : (sc a₀ c).scLattice K) (y : cocharacterLattice dH.toSplitPinning.torus)
    (n : ℕ+) (v : ℂˣ) : Prop :=
  ∃ d, (sc a₀ c).corootMap K ν = ℓ (y + (n : ℤ) • d) ≫ e.hom ∧
    c.sT (ofAdd (ℓ d ≫ e.hom)) = v

omit [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [TopologicalSpace W]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] in
private theorem unique {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    {ν : (sc a₀ c).scLattice K} {y : cocharacterLattice dH.toSplitPinning.torus}
    {n : ℕ+} {v w : ℂˣ}
    (hv : Coord a₀ ℓ c e ν y n v) (hw : Coord a₀ ℓ c e ν y n w) : v = w := by
  obtain ⟨d, h, rfl⟩ := hv
  obtain ⟨d', h', rfl⟩ := hw
  have he := h.symm.trans h'
  simp only [map_add, map_zsmul, Preadditive.add_comp, Preadditive.zsmul_comp,
    add_right_inj] at he
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  exact congrArg (fun m => c.sT (ofAdd m))
    (ylat_smul_injective (K := K) c.isMaximal.1 hn he)

private theorem same_value
    {hH hH' : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {eH' : dH.toSplitPinning.torus ≅ (B).obj c'.torusH}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    {e' : dG.toSplitPinning.torus ≅ (B).obj c'.torus}
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' c'.imageInG c')
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heH' : IsConjugatingIso dH c'.inclusionH hH' eH')
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (hℓ' : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH'.hom ≫ (B).map c'.embedding = ℓ y ≫ e'.hom)
    (d : cocharacterLattice dH.toSplitPinning.torus) :
    c.sT (ofAdd (ℓ d ≫ e.hom)) = c'.sT (ofAdd (ℓ d ≫ e'.hom)) := by
  obtain ⟨_, -, -, -, -, -, hL⟩ := hd.dualH
  have hcomp := hL.1.injective ((dualTorus_transport_eq_of_isConjugatingIso hd hc heH).trans
    (dualTorus_transport_eq_of_isConjugatingIso hd hc' heH').symm)
  rw [← hℓ, ← hℓ']
  exact DFunLike.congr_fun hcomp (ofAdd d)

private theorem move
    {hH hHb : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {eHb : dH.toSplitPinning.torus ≅ (B).obj b.torusH}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    {eb : dG.toSplitPinning.torus ≅ (B).obj b.torus}
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hb : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH b.imageInG b)
    (ht : CentralizerLeTorus F K (sc a₀ c) c.image)
    (hs : CentralizerLeTorus F K (sc a₀ b) b.image)
    (k : affinePoints a₀.cover (CommAlgCat.of F K))
    (hk : coverPoints F K a₀ k * GaloisPoint.extend F K G c.imageInG * (coverPoints F K a₀ k)⁻¹ =
      GaloisPoint.extend F K G b.imageInG)
    (f : (sc a₀ c).scTorus ≅ (sc a₀ b).scTorus)
    (hf : ∀ t, scTorusPoints F K (sc a₀ b) (pts K f.hom t) =
      k * scTorusPoints F K (sc a₀ c) t * k⁻¹)
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heHb : IsConjugatingIso dH b.inclusionH hHb eHb)
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (hℓb : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eHb.hom ≫ (B).map b.embedding = ℓ y ≫ eb.hom)
    {ν : (sc a₀ c).scLattice K} {y : cocharacterLattice dH.toSplitPinning.torus}
    {n : ℕ+} {v : ℂˣ}
    (hdvd : ∀ j, (n : ℤ) ∣ dH.toSplitPinning.rootDatum.toLinearMap
      (dH.toSplitPinning.rootDatum.root j) y)
    (hv : Coord a₀ ℓ c e ν y n v) : Coord a₀ ℓ b eb (latticeMap f.hom ν) y n v := by
  obtain ⟨d, h, rfl⟩ := hv
  obtain ⟨a, t, ha, ht', hf'⟩ := compare_admissible hd hc hb ht hs k hk f hf
  obtain ⟨d', hd', he⟩ := transport_coordinate heH heHb hℓ hℓb f a t ha ht' hf' ν _ h (n : ℤ)
    (by
      intro j
      rw [map_add, map_zsmul, zsmul_eq_mul]
      exact dvd_add (hdvd j) (dvd_mul_right _ _))
  refine ⟨d + d', ?_, ?_⟩
  · rwa [smul_add, ← add_assoc]
  · rw [map_add, Preadditive.add_comp, ofAdd_add, map_mul, pinned_trivial hd hb heHb hℓb d' hd',
      mul_one]
    exact (same_value hd hc hb heH heHb hℓ hℓb d).symm

omit [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [TopologicalSpace W]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom] [IsAffineHom a₀.cover.X.hom]
  [LocallyOfFiniteType a₀.cover.X.hom] in
private theorem refl_lift
    {l : (sc a₀ c).scTorus ⟶ U} {r : (sc a₀ c').scTorus ⟶ U}
    (hq : IsInvariantQuotient F K (sc a₀ c).scInclusion (sc a₀ c').scInclusion l r)
    (φ : (sc a₀ c).scLattice K →+ (sc a₀ c').scLattice K)
    (x : affinePoints a₀.cover (CommAlgCat.of F K))
    (hx : ∀ ν (z : Kˣ), scTorusPoints F K (sc a₀ c') (cocharacterEval (φ ν) z) =
      x * scTorusPoints F K (sc a₀ c) (cocharacterEval ν z) * x⁻¹)
    {ν : (sc a₀ c).scLattice K} {ν' : (sc a₀ c').scLattice K}
    {n : ℕ+} {m : Ylat F K U}
    (hm : (n : ℤ) • m = latticeMap r ν' - latticeMap l ν) :
    (∀ ζ : Kˣ, ζ ^ (n : ℕ) = 1 → scTorusPoints F K (sc a₀ c) (cocharacterEval ν ζ) ∈
      Subgroup.center (affinePoints a₀.cover (CommAlgCat.of F K))) ∧
    ∃ δ : (sc a₀ c').scLattice K, ν' - φ ν = (n : ℤ) • δ := by
  obtain ⟨hz, δ, hδ⟩ := divisible_lift (c := c) (c' := c') (b := c) (b' := c') hq 1 1
    (Iso.refl _) (Iso.refl _)
    (by intro t; rw [Iso.refl_hom, show pts K (𝟙 _) t = t by
          change t ≫ 𝟙 _ = _; rw [Category.comp_id], one_mul, inv_one, mul_one])
    (by intro t; rw [Iso.refl_hom, show pts K (𝟙 _) t = t by
          change t ≫ 𝟙 _ = _; rw [Category.comp_id], one_mul, inv_one, mul_one])
    φ x hx m ν ν' n hm
  refine ⟨hz, δ, ?_⟩
  simpa only [Iso.refl_hom, latticeMap_apply, CategoryTheory.Functor.map_id, Category.comp_id]
    using hδ

private theorem step
    {hH hH' : affinePoints H (CommAlgCat.of F K)}
    {eH : dH.toSplitPinning.torus ≅ (B).obj c.torusH}
    {eH' : dH.toSplitPinning.torus ≅ (B).obj c'.torusH}
    {e : dG.toSplitPinning.torus ≅ (B).obj c.torus}
    {e' : dG.toSplitPinning.torus ≅ (B).obj c'.torus}
    {l : (sc a₀ c).scTorus ⟶ U} {r : (sc a₀ c').scTorus ⟶ U}
    {κ : fixedDual (torusAction F K U)}
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (hc : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH c.imageInG c)
    (hc' : IsQuasiSplitChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH γH' c'.imageInG c')
    (hq : IsInvariantQuotient F K (sc a₀ c).scInclusion (sc a₀ c').scInclusion l r)
    (heH : IsConjugatingIso dH c.inclusionH hH eH)
    (heH' : IsConjugatingIso dH c'.inclusionH hH' eH')
    (hℓ : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH.hom ≫ (B).map c.embedding = ℓ y ≫ e.hom)
    (hℓ' : ∀ y : cocharacterLattice dH.toSplitPinning.torus,
      y ≫ eH'.hom ≫ (B).map c'.embedding = ℓ y ≫ e'.hom)
    (φ : (sc a₀ c).scLattice K →+ (sc a₀ c').scLattice K)
    (hφ : ∀ ν, (sc a₀ c').corootMap K (φ ν) = (sc a₀ c).corootMap K ν ≫ e.inv ≫ e'.hom)
    (x : affinePoints a₀.cover (CommAlgCat.of F K))
    (hx : ∀ ν (z : Kˣ), scTorusPoints F K (sc a₀ c') (cocharacterEval (φ ν) z) =
      x * scTorusPoints F K (sc a₀ c) (cocharacterEval ν z) * x⁻¹)
    (hr : ∀ ν', κ.val (ofAdd (latticeMap r ν')) = c'.sT (ofAdd ((sc a₀ c').corootMap K ν')))
    (hsat : ∀ (m : Ylat F K U) (ν : (sc a₀ c).scLattice K) (n : ℤ), n ≠ 0 →
      n • m = latticeMap r (φ ν) - latticeMap l ν → κ.val (ofAdd m) = 1)
    {ν : (sc a₀ c).scLattice K} {ν' : (sc a₀ c').scLattice K}
    {y : cocharacterLattice dH.toSplitPinning.torus} {n : ℕ+} {v : ℂˣ} {m : Ylat F K U}
    (hm : (n : ℤ) • m = latticeMap r ν' - latticeMap l ν)
    (hv : Coord a₀ ℓ c e ν y n v) :
    Coord a₀ ℓ c' e' ν' y n (v * κ.val (ofAdd m)) := by
  obtain ⟨d, h, rfl⟩ := hv
  obtain ⟨-, δ, hδ⟩ := refl_lift (c := c) (c' := c') hq φ x hx hm
  have hn : (n : ℤ) ≠ 0 := by exact_mod_cast n.ne_zero
  have he : κ.val (ofAdd m) = κ.val (ofAdd (latticeMap r δ)) := by
    have hs := hsat (m - latticeMap r δ) ν _ hn (by
      rw [smul_sub, hm, ← map_zsmul, ← hδ, map_sub]
      abel)
    rw [sub_eq_add_neg, ofAdd_add, ofAdd_neg, map_mul, map_inv, mul_inv_eq_one] at hs
    exact hs
  obtain ⟨d', hd'⟩ := surjective_pinned hd ((sc a₀ c').corootMap K δ ≫ e'.inv)
  have hdδ : (sc a₀ c').corootMap K δ = ℓ d' ≫ e'.hom := by
    rw [hd', Category.assoc, Iso.inv_hom_id, Category.comp_id]
  refine ⟨d + d', ?_, ?_⟩
  · rw [show ν' = (n : ℤ) • δ + φ ν from sub_eq_iff_eq_add.mp hδ, map_add, map_zsmul,
      hdδ, hφ, h, Category.assoc, Iso.hom_inv_id_assoc, smul_add, ← add_assoc,
      add_comm]
    simp only [map_add, map_zsmul, Preadditive.add_comp, Preadditive.zsmul_comp]
  · rw [map_add, Preadditive.add_comp, ofAdd_add, map_mul, he, hr, hdδ,
      same_value hd hc hc' heH heH' hℓ hℓ' d]

omit [IsAffineHom G'.X.hom] in
/-- After passing to common coordinates at the three points, evaluation
on any three compatible cocharacters satisfies the product law. -/
theorem dual
    {H₁ H₂ H₃ : affinePoints H (CommAlgCat.of F F)}
    {G₁ G₂ G₃ : affinePoints G' (CommAlgCat.of F F)}
    {c₁ c₂ c₃ b₁ b₂ b₃ : QuasiSplitChoice F K L G H}
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {l : (sc a₀ c₁).scTorus ⟶ T} {r : (sc a₀ c₂).scTorus ⟶ T}
    {p : (sc a₀ b₂).scTorus ⟶ U} {p' : (sc a₀ c₃).scTorus ⟶ U}
    {s : (sc a₀ b₁).scTorus ⟶ V} {s' : (sc a₀ b₃).scTorus ⟶ V}
    {κ : fixedDual (torusAction F K T)} {κ' : fixedDual (torusAction F K U)}
    {ρ : fixedDual (torusAction F K V)}
    (hd : TransferFactor.Weil.IsQuasiSplitTransferData D q a₀ dsc dG dH ℓ pair art jH s₀ sH)
    (h₁₂ : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u H₁ H₂ G₁ G₂ c₁ c₂ l r)
    (h₂₃ : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u H₂ H₃ G₂ G₃ b₂ c₃ p p')
    (h₁₃ : IsInnerFormChoice D q a₀ dsc dG dH ℓ pair art jH s₀ sH ψ u H₁ H₃ G₁ G₃ b₁ b₃ s s')
    (k₁ : affinePoints a₀.cover (CommAlgCat.of F K))
    (f₁ : (sc a₀ c₁).scTorus ≅ (sc a₀ b₁).scTorus)
    (ht₁ : CentralizerLeTorus F K (sc a₀ c₁) c₁.image)
    (hs₁ : CentralizerLeTorus F K (sc a₀ b₁) b₁.image)
    (hk₁ : coverPoints F K a₀ k₁ * GaloisPoint.extend F K G c₁.imageInG * (coverPoints F K a₀ k₁)⁻¹ =
      GaloisPoint.extend F K G b₁.imageInG)
    (hf₁ : ∀ t, scTorusPoints F K (sc a₀ b₁) (pts K f₁.hom t) =
      k₁ * scTorusPoints F K (sc a₀ c₁) t * k₁⁻¹)
    (k₂ : affinePoints a₀.cover (CommAlgCat.of F K))
    (f₂ : (sc a₀ c₂).scTorus ≅ (sc a₀ b₂).scTorus)
    (ht₂ : CentralizerLeTorus F K (sc a₀ c₂) c₂.image)
    (hs₂ : CentralizerLeTorus F K (sc a₀ b₂) b₂.image)
    (hk₂ : coverPoints F K a₀ k₂ * GaloisPoint.extend F K G c₂.imageInG * (coverPoints F K a₀ k₂)⁻¹ =
      GaloisPoint.extend F K G b₂.imageInG)
    (hf₂ : ∀ t, scTorusPoints F K (sc a₀ b₂) (pts K f₂.hom t) =
      k₂ * scTorusPoints F K (sc a₀ c₂) t * k₂⁻¹)
    (k₃ : affinePoints a₀.cover (CommAlgCat.of F K))
    (f₃ : (sc a₀ c₃).scTorus ≅ (sc a₀ b₃).scTorus)
    (ht₃ : CentralizerLeTorus F K (sc a₀ c₃) c₃.image)
    (hs₃ : CentralizerLeTorus F K (sc a₀ b₃) b₃.image)
    (hk₃ : coverPoints F K a₀ k₃ * GaloisPoint.extend F K G c₃.imageInG * (coverPoints F K a₀ k₃)⁻¹ =
      GaloisPoint.extend F K G b₃.imageInG)
    (hf₃ : ∀ t, scTorusPoints F K (sc a₀ b₃) (pts K f₃.hom t) =
      k₃ * scTorusPoints F K (sc a₀ c₃) t * k₃⁻¹)
    (hκ₁₂ : IsSUElement a₀ dG dH ℓ c₁.inclusion c₁.isMaximal c₂.inclusion c₂.isMaximal
      c₁.inclusionH c₂.inclusionH c₁.embedding c₂.embedding l r c₁.sT c₂.sT κ.val)
    (hκ₂₃ : IsSUElement a₀ dG dH ℓ b₂.inclusion b₂.isMaximal c₃.inclusion c₃.isMaximal
      b₂.inclusionH c₃.inclusionH b₂.embedding c₃.embedding p p' b₂.sT c₃.sT κ'.val)
    (hκ₁₃ : IsSUElement a₀ dG dH ℓ b₁.inclusion b₁.isMaximal b₃.inclusion b₃.isMaximal
      b₁.inclusionH b₃.inclusionH b₁.embedding b₃.embedding s s' b₁.sT b₃.sT ρ.val)
    (n : ℕ+) (ν₁ : Ylat F K (sc a₀ c₁).scTorus) (ν₂ : Ylat F K (sc a₀ c₂).scTorus)
    (ν₃ : Ylat F K (sc a₀ c₃).scTorus) (m : Ylat F K T) (m' : Ylat F K U) (m'' : Ylat F K V)
    (hm : (n : ℤ) • m = latticeMap r ν₂ - latticeMap l ν₁)
    (hm' : (n : ℤ) • m' = latticeMap p' ν₃ - latticeMap (f₂.hom ≫ p) ν₂)
    (hm'' : (n : ℤ) • m'' = latticeMap (f₃.hom ≫ s') ν₃ - latticeMap (f₁.hom ≫ s) ν₁) :
    κ.val (ofAdd m) * κ'.val (ofAdd m') = ρ.val (ofAdd m'') := by
  obtain ⟨_, _, e₁, e₂, _, _, _, _, φ₁₂, he₁, he₂, hH₁, hH₂, hℓ₁, hℓ₂,
    hφ₁₂, -, hr₁₂, hsat₁₂⟩ := hκ₁₂
  obtain ⟨x₁₂, hx₁₂⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG c₁.inclusion c₁.isMaximal
    c₂.inclusion c₂.isMaximal he₁ he₂ φ₁₂ hφ₁₂
  obtain ⟨_, _, e₂b, e₃, _, _, _, _, φ₂₃, he₂b, he₃, hH₂b, hH₃, hℓ₂b, hℓ₃,
    hφ₂₃, -, hr₂₃, hsat₂₃⟩ := hκ₂₃
  obtain ⟨x₂₃, hx₂₃⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG b₂.inclusion b₂.isMaximal
    c₃.inclusion c₃.isMaximal he₂b he₃ φ₂₃ hφ₂₃
  obtain ⟨_, _, e₁b, e₃b, _, _, _, _, φ₁₃, he₁b, he₃b, hH₁b, hH₃b, hℓ₁b, hℓ₃b,
    hφ₁₃, -, hr₁₃, hsat₁₃⟩ := hκ₁₃
  obtain ⟨x₁₃, hx₁₃⟩ := exists_scTorusPoints_cocharacterEval_conj a₀ dG b₁.inclusion b₁.isMaximal
    b₃.inclusion b₃.isMaximal he₁b he₃b φ₁₃ hφ₁₃
  obtain ⟨y, hy⟩ := surjective_pinned hd ((sc a₀ c₁).corootMap K ν₁ ≫ e₁.inv)
  have hy₁ : (sc a₀ c₁).corootMap K ν₁ = ℓ y ≫ e₁.hom := by
    rw [hy, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  have hz := (refl_lift (c := c₁) (c' := c₂) h₁₂.quotient φ₁₂ x₁₂ hx₁₂ hm).1
  have hdvd := dvd_of_central hd h₁₂.choice hH₁ hℓ₁ ν₁ y hy₁ n hz
  have v₁ : Coord a₀ ℓ c₁ e₁ ν₁ y n 1 := ⟨0, by simpa using hy₁, by simp⟩
  have v₂ := step hd h₁₂.choice h₁₂.choice' h₁₂.quotient hH₁ hH₂ hℓ₁ hℓ₂
    φ₁₂ hφ₁₂ x₁₂ hx₁₂ hr₁₂ hsat₁₂ hm v₁
  have v₂b := move hd h₁₂.choice' h₂₃.choice ht₂ hs₂ k₂ hk₂ f₂ hf₂ hH₂ hH₂b hℓ₂ hℓ₂b hdvd v₂
  have hm₂₃ : (n : ℤ) • m' = latticeMap p' ν₃ - latticeMap p (latticeMap f₂.hom ν₂) := by
    simpa only [latticeMap_apply, CategoryTheory.Functor.map_comp, Category.assoc] using hm'
  have v₃ := step hd h₂₃.choice h₂₃.choice' h₂₃.quotient hH₂b hH₃ hℓ₂b hℓ₃
    φ₂₃ hφ₂₃ x₂₃ hx₂₃ hr₂₃ hsat₂₃ hm₂₃ v₂b
  have v₃b := move hd h₂₃.choice' h₁₃.choice' ht₃ hs₃ k₃ hk₃ f₃ hf₃ hH₃ hH₃b hℓ₃ hℓ₃b hdvd v₃
  have v₁b := move hd h₁₂.choice h₁₃.choice ht₁ hs₁ k₁ hk₁ f₁ hf₁ hH₁ hH₁b hℓ₁ hℓ₁b hdvd v₁
  have hm₁₃ : (n : ℤ) • m'' =
      latticeMap s' (latticeMap f₃.hom ν₃) - latticeMap s (latticeMap f₁.hom ν₁) := by
    simpa only [latticeMap_apply, CategoryTheory.Functor.map_comp, Category.assoc] using hm''
  have v₁₃ := step hd h₁₃.choice h₁₃.choice' h₁₃.quotient hH₁b hH₃b hℓ₁b hℓ₃b
    φ₁₃ hφ₁₃ x₁₃ hx₁₃ hr₁₃ hsat₁₃ hm₁₃ v₁b
  simpa only [one_mul] using unique v₃b v₁₃

end Triangle

end Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

end

section

set_option linter.unusedSectionVars false

open Langlands.Endoscopy.TransferFactor.Weil.Inner (pts pts_comp sc)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open Langlands.Endoscopy.LocalDuality Langlands.Endoscopy.Data Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Rigid
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor.Arch.Weil

universe u

namespace Inner

variable {F K : Type u} [Field F] [Field K] [Algebra F K]

section Correction

variable [CharZero F] [Fact (Nonempty (F ≃+* ℝ) ∨ Nonempty (F ≃+* ℂ))] [IsSepClosure F K]
  {A B C T : CommGroupScheme (Spec (CommRingCat.of F))}
  {l : A ⟶ T} {r : B ⟶ T} {κ : fixedDual (torusAction F K T)} {v w : ℂˣ}
  {x : (K ≃ₐ[F] K) → affinePoints A.toGrp (CommAlgCat.of F K)}
  {y : (K ≃ₐ[F] K) → affinePoints B.toGrp (CommAlgCat.of F K)}
  {z : (K ≃ₐ[F] K) → affinePoints C.toGrp (CommAlgCat.of F K)}

private theorem adjust_left (_hA : IsTorus A.toGrp) (hT : IsTorus T.toGrp)
    (hv : PairValue x y l r κ v) (f : C ⟶ A)
    {κA : fixedDual (torusAction F K A)} (hp : IsDualPullback F K l κA κ)
    (a : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints A.toGrp (CommAlgCat.of F K)))
    (ha : IsLocallyConstant a.val) (hw : HasSignValue F K A κA (lcClass a ha) w)
    (hx : ∀ σ, x σ = pts K f (z σ) * a.val σ) :
    PairValue z y (f ≫ l) r κ (v * w) := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  obtain ⟨t, ht, he, hv⟩ := hv
  obtain ⟨χ, hχ⟩ := exists_hom_hasSignValue_iff T hT κ
  have hv' := (hχ _ _).mp hv
  have hw' := (hχ _ _).mp (hasSignValue_torusH1Map F K _ _ l hp hw)
  rw [torusH1Map_lcClass_eq_mapCocycle] at hw'
  have hm := (map_mul χ _ _).trans (congrArg₂ (· * ·) hv' hw')
  rw [← lcClass_mulCocycle_eq] at hm
  refine ⟨_, _, ?_, (hχ _ _).mpr hm⟩
  intro σ
  change t.val σ * pts K l (a.val σ) = _
  rw [he, hx, map_mul, pts_comp, mul_inv_rev, mul_comm _ (pts K l (a.val σ)),
    mul_assoc _ _ (pts K r (y σ)), mul_inv_cancel_left]

private theorem adjust_right (_hB : IsTorus B.toGrp) (hT : IsTorus T.toGrp)
    (hv : PairValue x y l r κ v) (f : C ⟶ B)
    {κB : fixedDual (torusAction F K B)} (hp : IsDualPullback F K r κB κ)
    (a : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (affinePoints B.toGrp (CommAlgCat.of F K)))
    (ha : IsLocallyConstant a.val) (hw : HasSignValue F K B κB (lcClass a ha) w)
    (hy : ∀ σ, y σ = pts K f (z σ) * a.val σ) :
    PairValue x z l (f ≫ r) κ (v * w⁻¹) := by
  let _ : Fact Arch.TorusDualityStatement.{u} := ⟨Arch.torusDuality⟩
  obtain ⟨t, ht, he, hv⟩ := hv
  obtain ⟨χ, hχ⟩ := exists_hom_hasSignValue_iff T hT κ
  have hv' := (hχ _ _).mp hv
  have hw' := (hχ _ _).mp (hasSignValue_torusH1Map F K _ _ r hp hw)
  rw [torusH1Map_lcClass_eq_mapCocycle] at hw'
  have hi := (map_inv χ _).trans (congrArg Inv.inv hw')
  have hm := (map_mul χ _ _).trans (congrArg₂ (· * ·) hv' hi)
  rw [← lcClass_invCocycle_eq, ← lcClass_mulCocycle_eq] at hm
  refine ⟨_, _, ?_, (hχ _ _).mpr hm⟩
  intro σ
  change t.val σ * (pts K r (a.val σ))⁻¹ = _
  rw [he, hy, map_mul, pts_comp]
  group

end Correction

private theorem cancel (a b c : ℂ) (hb : b ≠ 0) (u v w i j k : ℂˣ)
    (h : u * (v * j) = w * i * k⁻¹) :
    a / b * (u : ℂ) * (b * j / c * v) = a * i / (c * k) * w := by
  have he := congrArg Units.val h
  simp only [Units.val_mul, Units.val_inv_eq_inv_val] at he
  calc
    _ = b⁻¹ * b * (a / c * ((u : ℂ) * (v * (j : ℂ)))) := by
      simp only [div_eq_mul_inv]
      ring
    _ = _ := by
      rw [inv_mul_cancel₀ hb, one_mul, he, div_eq_mul_inv, div_eq_mul_inv, mul_inv_rev]
      ring

end Inner

open Langlands.Endoscopy.TransferFactor.Arch.Weil.Inner

/-- Langlands–Shelstad, Lemma 4.1.A for the relative factor of an inner form. -/
theorem innerFormRelativeFactorTransitivity :
    InnerFormRelativeFactorTransitivityStatement.{u} := by
  intro F K _ _ _ _ _ _ W _ _ L aL D q G G' H _ _ _ _ _ a₀ _ _ dsc dG dH ℓ pair art jH
    s₀ sH v ψ u hd _ H₁ H₂ H₃ G₁ G₂ G₃ r₁₂ r₂₃ r₁₃ hreg₁ hreg₂ hreg₃ hr₁₂ hr₂₃ hr₁₃
  obtain ⟨c₁, c₂, T, l, r, h₁₂, rfl⟩ := hr₁₂
  obtain ⟨b₂, c₃, U, p, p', h₂₃, rfl⟩ := hr₂₃
  obtain ⟨b₁, b₃, V, s, s', h₁₃, rfl⟩ := hr₁₃
  unfold deltaIIIOneRel
  rw [dite_eq_left h₁₂.deltaIIIOne, dite_eq_left h₂₃.deltaIIIOne, dite_eq_left h₁₃.deltaIIIOne]
  obtain ⟨_, κ, ⟨z, hz, ⟨h₁, h₂, x₁, x₂, hh₁, hh₂, hx⟩, rfl⟩, hκ, hv⟩ :=
    h₁₂.deltaIIIOne.choose_spec
  obtain ⟨_, κ', ⟨t, ht, ⟨d₂, h₃, y₂, x₃, hd₂, hh₃, hy⟩, rfl⟩, hκ', hv'⟩ :=
    h₂₃.deltaIIIOne.choose_spec
  obtain ⟨_, ρ, ⟨q₀, hq₀, ⟨d₁, d₃, y₁, y₃, hd₁, hd₃, hu⟩, rfl⟩, hρ, hv''⟩ :=
    h₁₃.deltaIIIOne.choose_spec
  obtain ⟨f₁, A₁, hA₁, κ₁, w₁, ht₁, hs₁, hk₁, hf₁, ha₁, hκ₁, hw₁, hQ₁⟩ :=
    one_side (ψ := ψ) v hd h₁₂.choice h₁₃.choice hreg₁ h₁ d₁ hh₁ hd₁
  obtain ⟨f₂, A₂, hA₂, κ₂, w₂, ht₂, hs₂, hk₂, hf₂, ha₂, hκ₂, hw₂, hQ₂⟩ :=
    one_side (ψ := ψ) v hd h₁₂.choice' h₂₃.choice hreg₂ h₂ d₂ hh₂ hd₂
  obtain ⟨f₃, A₃, hA₃, κ₃, w₃, ht₃, hs₃, hk₃, hf₃, ha₃, hκ₃, hw₃, hQ₃⟩ :=
    one_side (ψ := ψ) v hd h₂₃.choice' h₁₃.choice' hreg₃ h₃ d₃ hh₃ hd₃
  have hdual := Triangle.dual (κ := κ) (κ' := κ') (ρ := ρ) hd h₁₂ h₂₃ h₁₃
    _ f₁ ht₁ hs₁ hk₁ hf₁ _ f₂ ht₂ hs₂ hk₂ hf₂ _ f₃ ht₃ hs₃ hk₃ hf₃ hκ hκ' hρ
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hp, -, -⟩ := hκ'
  obtain ⟨_, _, _, _, _, _, _, _, _, -, -, -, -, -, -, -, hs, hs', -⟩ := hρ
  have hp₂ : IsDualPullback F K p κ₂ κ' := by
    intro ν
    rw [hκ₂]
    exact (hp ν).symm
  have hs₁' : IsDualPullback F K s κ₁ ρ := by
    intro ν
    rw [hκ₁]
    exact (hs ν).symm
  have hs₃' : IsDualPullback F K s' κ₃ ρ := by
    intro ν
    rw [hκ₃]
    exact (hs' ν).symm
  have hv₁₂ : PairValue x₁ x₂ l r κ h₁₂.deltaIIIOne.choose :=
    ⟨z, hz, fun σ => (hx σ).2.2, hv⟩
  have hv₂₃ : PairValue y₂ x₃ p p' κ' h₂₃.deltaIIIOne.choose :=
    ⟨t, ht, fun σ => (hy σ).2.2, hv'⟩
  have hv₁₃ : PairValue y₁ y₃ s s' ρ h₁₃.deltaIIIOne.choose :=
    ⟨q₀, hq₀, fun σ => (hu σ).2.2, hv''⟩
  have hv₂₃' := adjust_left (z := x₂) (sc a₀ b₂).scPreimage_isTorus h₂₃.quotient.isTorus
    hv₂₃ f₂.hom hp₂ A₂ hA₂ hw₂ (fun σ => by
      apply scTorusPoints_injective F K (sc a₀ b₂)
      rw [map_mul, hf₂, ha₂, (hx σ).2.1, (hy σ).1, smul_mul', smul_inv']
      group)
  have hv₁₃' := adjust_left (z := x₁) (sc a₀ b₁).scPreimage_isTorus h₁₃.quotient.isTorus
    hv₁₃ f₁.hom hs₁' A₁ hA₁ hw₁ (fun σ => by
      apply scTorusPoints_injective F K (sc a₀ b₁)
      rw [map_mul, hf₁, ha₁, (hx σ).1, (hu σ).1, smul_mul', smul_inv']
      group)
  have hv₁₃'' := adjust_right (z := x₃) (sc a₀ b₃).scPreimage_isTorus h₁₃.quotient.isTorus
    hv₁₃' f₃.hom hs₃' A₃ hA₃ hw₃ (fun σ => by
      apply scTorusPoints_injective F K (sc a₀ b₃)
      rw [map_mul, hf₃, ha₃, (hy σ).2.1, (hu σ).2.1, smul_mul', smul_inv']
      group)
  have hmul := pair_mul (sc a₀ c₁).scPreimage_isTorus (sc a₀ c₂).scPreimage_isTorus
    (sc a₀ c₃).scPreimage_isTorus h₁₂.quotient.isTorus h₂₃.quotient.isTorus
    h₁₃.quotient.isTorus hv₁₂ hv₂₃' hv₁₃'' hdual
  have hn := deltaQuasiSplitPart_ne_zero D q a₀ dsc dG dH ℓ pair art jH s₀ sH v hd
    (isStronglyRegularPoint_imageInG a₀ c₂ ht₂) h₁₂.choice'
  rw [hQ₁, hQ₂, hQ₃]
  exact Inner.cancel _ _ _ hn _ _ _ _ _ _ hmul

end Langlands.Endoscopy.TransferFactor.Arch.Weil

end
