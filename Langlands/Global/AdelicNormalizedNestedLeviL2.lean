import Langlands.Global.AdelicNormalizedNestedLeviAutomorphy
import Langlands.Global.AdelicNormalizedLeviSliceBasis
import Langlands.Global.AdelicIntertwiningLeviRestriction

/-! # Square-integrable normalized nested Levi slices -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj NNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.NestedLeviParabolic

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions RestrictionSplitCentre
  InducedInnerProductIntegrable

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {J₁ J : StandardIndex F G fam.i fam.ν}
  (t : NestedLeviParabolic fam J₁ J)
  [IsAffine t.P.X.left] [LocallyOfFiniteType t.P.X.hom]
  [IsAffine t.M.X.left] [LocallyOfFiniteType t.M.X.hom]
  {K : Subgroup (AdelicGroupPoints F G)} {KM : Subgroup (AdelicGroupPoints F (fam.M J))}
  {N d e : ℕ} (rho : MatrixRepresentation G (Fin N))
  (hsG : SmoothOfRelativeDimension d G.X.hom) (hsM : SmoothOfRelativeDimension e (fam.M J).X.hom)

local notation "M" => fam.M J
local notation "M₁" => fam.M J₁
local notation "P" => fam.P J
local notation "P₁" => fam.P J₁
local notation "MG" => fam.l J ≫ fam.p J
local notation "mG" => map F M G MG
local notation "ι" => map F t.M M (t.l ≫ t.p)
local notation "δ[" H "]" => halfModulusParameter F H
local notation "Hρ[" H "," m "]" => parameterPower F H (δ[H]) m
local notation "calcG" => adelicDifferentialCommutator_of_smooth F G hsG
local notation "calcM" => adelicDifferentialCommutator_of_smooth F M hsM

/-- An actual comparison of the Levi embeddings and the half moduli gives the
square-integrability of every normalized nested slice. -/
def NormalizedNestedLeviL2Statement : Prop :=
  J₁ ≤ J →
  ∀ (hKmax : IsMaximalCompactSubgroup F G K) (hKM : IsCompact (KM : Set (AdelicGroupPoints F M))),
    IsIwasawaCompact (fam.p fam.bot) K →
    (∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (K.comap (map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
    IsClosedSubgroup rho →
    (∀ a ∈ KM, mG a ∈ K) →
    ∀ (c : t.M ≅ M₁),
      (t.l ≫ t.p) ≫ MG = c.hom ≫ fam.l J₁ ≫ fam.p J₁ →
      (∀ m : AdelicGroupPoints F t.M,
        Hρ[P₁, map F t.M P₁ (c.hom ≫ fam.l J₁) m] =
          Hρ[P, map F M P (fam.l J) (ι m)] * Hρ[t.P, map F t.M t.P t.l m]) →
      ∀ (ψ : AdelicGroupPoints F G → ℂ),
        IsSquareIntegrableInducedForm K hKmax.1 rho hsG calcG (fam.p J₁) (fam.iU J₁) (fam.l J₁) ψ →
        ∀ k : K, IsSquareIntegrableInducedForm KM hKM (rho.restrict MG) hsM calcM t.p t.iU t.l
          (fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m k.val)

set_option maxHeartbeats 4500000 in
theorem normalizedNestedLeviL2 : t.NormalizedNestedLeviL2Statement (K := K) (KM := KM) rho hsG hsM := by
  intro hle hKmax hKM hbot hKLevi hrho hcompact c hc hδ ψ hψ k
  let f := fun m => normalizedLeviValue (fam.p J) (fam.l J) ψ m k.val
  let cA := map F t.M M₁ c.hom
  let ν := canonicalMeasure F t.M
  let dk := compactHaarProbability F M KM hKM
  let Q := CanonicalQuotient F t.M
  let Q₁ := CanonicalQuotient F M₁
  let : BorelSpace Q := canonicalQuotient_borelSpace F t.M centralSplitTorusCharacter t.levi.isConnectedReductive
  let : SFinite ν := inferInstanceAs (SFinite (Measure.map _ (normOneRationalQuotientHaarMeasure F t.M)))
  let hM₁ := (fam.isCompatible J₁).levi.isConnectedReductive
  have ha (m : AdelicGroupPoints F t.M) :
      mG (ι m) = map F P₁ G (fam.p J₁) (map F M₁ P₁ (fam.l J₁) (cA m)) := by
    simp only [← map_comp_apply_of_hom, Category.assoc, cA] at hc ⊢
    rw [← hc]
  have hδ' (m : AdelicGroupPoints F t.M) :
      Hρ[P₁, map F M₁ P₁ (fam.l J₁) (cA m)] =
        Hρ[P, map F M P (fam.l J) (ι m)] * Hρ[t.P, map F t.M t.P t.l m] := by
    rw [← map_comp_apply_of_hom]
    exact hδ m
  have hnorm (m : AdelicGroupPoints F t.M) (g : AdelicGroupPoints F M) :
      normalizedLeviValue t.p t.l f m g =
        parameterPower F P (-δ[P]) (map F M P (fam.l J) g) *
          normalizedLeviValue (fam.p J₁) (fam.l J₁) ψ (cA m) (mG g * k.val) := by
    simp only [normalizedLeviValue, f, ← map_comp_apply_of_hom (p := t.p), ← map_comp_apply_of_hom (p := fam.p J),
      map_mul, mul_assoc, ha]
    simp only [parameterPower_neg, parameterPower_mul, hδ', mul_inv_rev]
    ac_rfl
  refine ⟨t.normalizedNestedLeviAutomorphy rho hsG hsM hle hKmax hbot hKLevi hrho hcompact ψ k hψ.1,
    ?_, ?_⟩
  · intro m hm g
    let a := map F t.M t.P t.l m
    have hψm := hψ.2.1 (cA m) (map_mem_canonicalSubgroup c hm) (mG g * k.val)
    have hf : normalizedLeviValue (fam.p J₁) (fam.l J₁) ψ (cA m) (mG g * k.val) =
        ψ (mG g * k.val) := by
      rw [normalizedLeviValue, hψm, parameterPower_neg, inv_mul_cancel_left₀ (parameterPower_ne_zero _ _)]
    apply mul_left_cancel₀ (parameterPower_ne_zero (-δ[t.P]) a)
    change _ * f (map F t.P M t.p a * g) = _ * (_ * f g)
    have hcancel := InducedInnerProductIntegrable.parameterPower_add (-δ[t.P]) (δ[t.P]) a
    rw [← mul_assoc, ← hcancel, neg_add_cancel, parameterPower_zero, one_mul]
    rw [show map F t.P M t.p a = ι m from (map_comp_apply_of_hom (p := t.p) t.l m).symm]
    have he := hnorm m g
    rw [hf] at he
    exact he
  · obtain ⟨n, s, C, hC, hsum⟩ :=
      normalizedLeviSliceBasis (fam.p J₁) (fam.l J₁) hKmax ψ hψ.1.2.1 hψ.1.2.2.1
    let kG (x : KM) : K := ⟨mG x.val * k.val, K.mul_mem (hcompact x.val x.property) k.property⟩
    have hkG : Continuous kG := (((mG).continuous.comp continuous_subtype_val).mul_const _).subtype_mk _
    let v (i : Fin n) (q : Q₁) := normalizedLeviValue (fam.p J₁) (fam.l J₁) ψ q.out (s i).val
    let T := canonicalQuotientMap (F := F) c
    let u (i : Fin n) (q : Q) := v i (T q)
    obtain ⟨a, _, haμ⟩ := map_canonicalMeasure (F := F) c
    have hu (i : Fin n) : MemLp (u i) 2 ν := by
      have hv := memLp_normalizedLeviValue_slice hKmax hM₁ hψ (s i)
      have hmap : MemLp (v i) 2 (Measure.map T ν) := by
        rw [haμ]
        exact hv.smul_measure_nnreal
      exact hmap.comp_of_map (measurable_canonicalQuotientMap c).aemeasurable
    have huv (i : Fin n) (q : Q) :
        u i q = normalizedLeviValue (fam.p J₁) (fam.l J₁) ψ (cA q.out) (s i).val := by
      have he : T q = LeftCosetSpace.mk (canonicalRationalSubgroup F M₁) (cA q.out) :=
        (congrArg T (Quotient.out_eq q).symm).trans (canonicalQuotientMap_mk c q.out)
      change normalizedLeviValue (fam.p J₁) (fam.l J₁) ψ (T q).out (s i).val = _
      rw [he, LeftCosetSpace.out_mk_of_invariant (canonicalRationalSubgroup F M₁)
        (fun m => normalizedLeviValue (fam.p J₁) (fam.l J₁) ψ m (s i).val)
        (normalizedLeviValue_invariant (fam.p J₁) (fam.l J₁) hψ.1.1 hψ.2.1 (s i).val)]
    let W (z : KM × Q) := normalizedLeviValue t.p t.l f z.2.out z.1.val
    have hW : W = fun z => ∑ i, C (kG z.1) i * u i z.2 := by
      funext z
      have hlog : characterLog F M z.1.val = 0 :=
        characterLog_eq_zero_on_compactSubgroup F M KM hKM z.1.property
      have hPow : parameterPower F P (-δ[P]) (map F M P (fam.l J) z.1.val) = 1 := by
        simp only [parameterPower, characterLog_map, hlog, map_zero, Complex.exp_zero]
      simp only [W, hnorm, hPow, one_mul, huv]
      exact hsum (kG z.1) (cA z.2.out)
    have hmem (i : Fin n) : MemLp (fun z : KM × Q => C (kG z.1) i * u i z.2) 2 (dk.prod ν) := by
      have hsnd : MeasurePreserving Prod.snd (dk.prod ν) ν := measurePreserving_snd
      have hi := (hu i).comp_measurePreserving hsnd
      let : CompactSpace KM := isCompact_iff_compactSpace.mp hKM
      have hCi : Continuous (fun v : KM => C (kG v) i) := (hC i).comp hkG
      obtain ⟨B, hB⟩ := isCompact_univ.exists_bound_of_continuousOn hCi.continuousOn
      refine hi.of_le_mul (c := B)
        ((hCi.comp continuous_fst).aestronglyMeasurable.mul hi.aestronglyMeasurable) ?_
      filter_upwards with z
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_right (hB z.1 (Set.mem_univ _)) (norm_nonneg _)
    have hWLp : MemLp W 2 (dk.prod ν) := by
      rw [hW]
      exact memLp_finsetSum _ (fun i _ => hmem i)
    have hSq := (memLp_two_iff_integrable_sq_norm hWLp.aestronglyMeasurable).mp hWLp
    simp only [W, sq_norm_normalizedLeviValue] at hSq
    exact hSq

end Langlands.Global.StandardParabolicFamily.NestedLeviParabolic
