import Langlands.Covering.KazhdanPatterson.KPSmallPowerStarSign
import Langlands.Covering.KazhdanPatterson.KPRegularPowerDensity
import Langlands.Covering.KazhdanPatterson.KPRegularStarContinuity

/-! # Limiting quadratic signs under translation by block scalar squares -/

noncomputable section
namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar determinant BlockShape)
open BaseChange LocalClassField JacquetLanglands Filter _root_.Polynomial _root_.Topology
open HarmonicAnalysis UnitConjugation
open private EllipticStar.matrixResultant EllipticStar.matrixResultant_map
  EllipticStar.matrixResultant_ne_zero from Langlands.Covering.KazhdanPatterson.KPRegularPowerDensity
open private mem_levi_of_distinct from Langlands.Covering.KazhdanPatterson.KPSplitTorsionLevi

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}

omit [CharZero F] in
/-- A line joining two elements of the centralizer stays in it. If one endpoint
has regular power we can arrange the same condition arbitrarily near the other. -/
private theorem commuting_perturb (z b g : GeneralLinear r F) (hb : Commute z b) (hg : Commute z g)
    (hr : IsRegularSemisimple (g ^ n)) {P : GeneralLinear r F → Prop} (hp : ∀ᶠ x in 𝓝 b, P x) :
    ∃ x, Commute z x ∧ IsRegularSemisimple (x ^ n) ∧ P x := by
  have := LocalFieldTopology.t2Space F
  let D := matrixLinePolynomial b.val g.val
  let L := fun t : F => b.val + t • (g.val - b.val)
  let p := EllipticStar.matrixResultant (D ^ n)
  have he (t : F) : p.eval t = EllipticStar.matrixResultant (L t ^ n) := by
    change evalRingHom t (EllipticStar.matrixResultant (D ^ n)) = _
    have hd : (evalRingHom t).mapMatrix D = L t := matrixLinePolynomial_eval _ _ _
    rw [← EllipticStar.matrixResultant_map, ← RingHom.mapMatrix_apply, map_pow, hd]
  have hne : p ≠ 0 := by
    intro h
    have h1 := (EllipticStar.matrixResultant_ne_zero (g.val ^ n)).mpr hr
    apply h1
    simpa [L,h,add_comm] using (he 1).symm
  have hi := (isEmbedding_generalLinear_val (E := F) r).isInducing
  rw [hi.nhds_eq_comap] at hp
  obtain ⟨A,hA,ha⟩ := Filter.mem_comap.mp hp
  have hc : Continuous L := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : L 0 = b.val := by simp [L]
  have hu : ∀ᶠ t in 𝓝 (0 : F), (L t).det ≠ 0 := by
    apply hc.matrix_det.continuousAt.eventually_ne
    rw [h0]
    exact ((Matrix.isUnit_iff_isUnit_det _).mp b.isUnit).ne_zero
  have ht : ∀ᶠ t in 𝓝 (0 : F), L t ∈ A := hc.continuousAt.preimage_mem_nhds (h0 ▸ hA)
  have := LocalField.nhdsNE_zero_neBot F
  obtain ⟨t,⟨ht,hu⟩,hne⟩ := (((ht.and hu).filter_mono (nhdsWithin_le_nhds
    (s := {(0 : F)}ᶜ))).and ((eventually_eval_ne_zero_cofinite hne).filter_mono
      (nhdsNE_le_cofinite 0))).exists
  rw [he,EllipticStar.matrixResultant_ne_zero] at hne
  refine ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (L t) hu, ?_, hne, ha ht⟩
  apply Units.ext
  change z.val * L t = L t * z.val
  have h1 : z.val * b.val = b.val * z.val := congrArg Units.val hb.eq
  have h2 : z.val * g.val = g.val * z.val := congrArg Units.val hg.eq
  simp only [L,mul_add,add_mul,mul_smul_comm,smul_mul_assoc,mul_sub,sub_mul,h1,h2]

set_option maxHeartbeats 900000 in
private theorem block_square (B : BlockShape r) (a : Fin B.length → Fˣ)
    (ha : ∀ i, ∃ b : Fˣ, a i = b ^ 2) (d : B.Levi F) (he : Even n)
    (hr : IsRegularSemisimple (B.leviEmbedding F d ^ n))
    (hr' : IsRegularSemisimple ((B.blockScalar F a * B.leviEmbedding F d) ^ n)) :
    kpStarSign (B.blockScalar F a * B.leviEmbedding F d) = kpStarSign (B.leviEmbedding F d) := by
  let t := B.blockScalarLevi F a
  have ht : B.blockScalar F a * B.leviEmbedding F d = B.leviEmbedding F (t * d) :=
    (map_mul (B.leviEmbedding F) t d).symm
  rw [ht] at hr' ⊢
  rw [kpStarSign_leviEmbedding B _ he hr', kpStarSign_leviEmbedding B _ he hr]
  rw [← map_pow] at hr
  have hd (i : Fin B.length) : ∃ b : Fˣ, determinant ((t*d) i) = determinant (d i) * b ^ 2 := by
    obtain ⟨b,hb⟩ := ha i
    refine ⟨determinant (scalar b : GeneralLinear (B.size i) F),?_⟩
    rw [Pi.mul_apply, show t i = scalar (a i) from rfl]
    rw [hb,map_mul,map_pow,map_pow,mul_comm]
  refine congrArg₂ (· * ·) ?_ ?_
  · refine Finset.prod_congr rfl fun i _ => ?_
    have hl := kpStarSignScalarLaw_of_regular_pow (d i) he (show IsRegularSemisimple (d i ^ n) from isRegularSemisimple_block B hr i) (a i)
    unfold KPStarSignScalarLaw at hl
    obtain ⟨b,hb⟩ := ha i
    have hh : ∀ y, hilbertSymbol F (a i) y = 1 := fun y => by rw [hb, hilbertSymbol_sq_left]
    rw [hh,mul_one] at hl
    rw [Pi.mul_apply, show t i = scalar (a i) from rfl]
    exact hl
  · refine Finset.prod_congr rfl fun p _ => ?_
    rw [(hd p.1.1).choose_spec,(hd p.1.2).choose_spec,hilbertSymbol_mul_sq_left,
      hilbertSymbol_mul_sq_right]

private theorem translated_sign (B : BlockShape (r+1)) (a : Fin B.length → Fˣ)
    (ha : ∀ i, ∃ b : Fˣ, a i = b ^ 2) (hd : Function.Injective a) (he : Even n) (hn : n ≠ 0)
    (g : GeneralLinear (r+1) F) (hc : Commute (B.blockScalar F a) g)
    (hr : IsRegularSemisimple (g ^ n)) {c : ℤˣ}
    (hs : ∀ᶠ x in 𝓝 ((B.blockScalar F a)⁻¹ * g), IsRegularSemisimple (x ^ n) → kpStarSign x = c) :
    kpStarSign g = c := by
  let z := B.blockScalar F a
  have h : ∀ᶠ x in 𝓝 g, IsRegularSemisimple (x ^ n) ∧ kpStarSign x = kpStarSign g := by
    refine Eventually.and ?_ (kpStarSign_eventually hn he hr)
    exact ((isOpen_regularSemisimple (F := F) (r+1)).preimage (continuous_id.pow n)).mem_nhds hr
  have ht : Tendsto (fun x => z*x) (𝓝 (z⁻¹*g)) (𝓝 g) := by
    simpa only [z, Pi.mul_apply, mul_inv_cancel_left] using! (continuous_const.mul continuous_id :
      Continuous (fun x => z*x)).tendsto (z⁻¹*g)
  obtain ⟨x,hx,hrx,hsx,hrz,hz⟩ := commuting_perturb z (z⁻¹*g) g
    ((Commute.refl z).inv_right.mul_right hc) hc hr (hs.and (ht.eventually h))
  obtain ⟨d,rfl⟩ := mem_levi_of_distinct B a hd x hx
  exact hz.symm.trans ((block_square B a ha d he hrx hrz).trans (hsx hrx))

/-- A sign germ pulls back from the untranslated matrix when the translating
block scalar is polynomial in the semisimple point and has distinct square entries. -/
def KPBlockSquareStarSignStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ}, 0 < r → n ≠ 0 → Even n →
    ∀ (B : BlockShape r) (a : Fin B.length → Fˣ), Function.Injective a →
      (∀ i, ∃ b : Fˣ, a i = b ^ 2) → ∀ s : GeneralLinear r F,
      (_root_.Algebra.lmul F _ s.val).IsSemisimple →
      (B.blockScalar F a).val ∈ _root_.Algebra.adjoin F {s.val} → ∀ c : ℤˣ,
      (∀ᶠ x in 𝓝 ((B.blockScalar F a)⁻¹ * s), IsRegularSemisimple (x ^ n) → kpStarSign x = c) →
      ∀ᶠ g in 𝓝 s, IsRegularSemisimple (g ^ n) → kpStarSign g = c

set_option maxHeartbeats 900000 in
theorem kpBlockSquareStarSign : KPBlockSquareStarSignStatement := by
  intro F _ _ _ _ _ r n hr hn he B a hd ha s hS hz c hs
  cases r with
  | zero => omega
  | succ r =>
    let A := Matrix (Fin (r + 1)) (Fin (r + 1)) F
    have : IsModuleTopology F A := inferInstanceAs (IsModuleTopology F (Fin (r + 1) → Fin (r + 1) → F))
    let z := B.blockScalar F a
    let Q := fun x : A => ∀ g : Aˣ, g.val = x → IsRegularSemisimple (g ^ n) → kpStarSign g = c
    have H : ∀ᶠ x in 𝓝 s.val, Q x := by
      apply kpEventuallyOfSlice s hS
      · intro u x hx g hg hreg
        have hw : (u⁻¹ * g * u).val = x := by
          change conjugationHomeomorph u⁻¹ g.val = x
          rw [hg, ← conjugationHomeomorph_mul, inv_mul_cancel, conjugationHomeomorph_one]
        have hwr : IsRegularSemisimple ((u⁻¹ * g * u) ^ n) := by
          have hp : (u⁻¹ * g * u) ^ n = u⁻¹ * g ^ n * u := by
            simpa using (conj_pow (a := u⁻¹) (b := g) (i := n))
          rwa [hp, isRegularSemisimple_conj_iff]
        exact (kpStarSign_conj u g).symm.trans (hx _ hw hwr)
      · let C := Subalgebra.centralizer F ({s.val} : Set A)
        have hv := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := A)
        have ht : Tendsto (fun X : C => 1 + X.val) (𝓝 0) (𝓝 (1 : A)) := by
          simpa only [Pi.add_apply, Subalgebra.coe_zero, add_zero] using! (continuous_const.add continuous_subtype_val :
            Continuous (fun X : C => (1 : A) + X.val)).tendsto 0
        have hnear : ∀ᶠ u in 𝓝 (1 : Aˣ), ∀ᶠ x in 𝓝 (z⁻¹ * (s*u)),
            IsRegularSemisimple (x ^ n) → kpStarSign x = c := by
          have hcont : Continuous (fun u => z⁻¹ * (s*u)) :=
            continuous_const.mul (continuous_const.mul continuous_id)
          exact (hcont.tendsto 1).eventually (by rw [mul_one]; exact eventually_eventually_nhds.mpr hs)
        filter_upwards [ht (hv.isOpenMap.image_mem_nhds (show _ ∈ 𝓝 (1 : Aˣ) from hnear))] with X hX
        obtain ⟨u,hu,hu'⟩ := hX
        have hsu : Commute s.val u.val := by
          rw [hu']
          exact (Commute.one_right _).add_right ((Subalgebra.mem_centralizer_iff F).mp X.property s.val rfl)
        have hc : Commute z (s*u) := by
          apply Units.ext
          exact (_root_.Algebra.commute_of_mem_adjoin_singleton_of_commute hz
            ((Commute.refl s.val).mul_left hsu.symm)).symm.eq
        intro g hg
        have hg' : g = s * u := Units.ext (by rw [Units.val_mul,hu']; exact hg)
        subst g
        exact fun hr' => translated_sign B a ha hd he hn _ hc hr' hu
    filter_upwards [(Units.continuous_val.tendsto s).eventually H] with g hg
    exact hg g rfl

end Langlands.KazhdanPatterson
