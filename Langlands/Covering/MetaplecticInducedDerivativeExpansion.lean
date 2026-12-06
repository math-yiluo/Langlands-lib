import Langlands.Covering.MetaplecticInducedBlockSlices
import Langlands.Covering.MetaplecticInducedLeviEnveloping
import Langlands.Global.AdelicBlockParabolicHeight

/-! # Finite block expansions for derivatives of induced Levi functions -/

noncomputable section

open Langlands.GeneralLinear Langlands.Global Langlands.Global.ArchimedeanGL

universe u v

namespace Langlands.Covering.GenuineAutomorphic

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {E : Type v} [Group E] [TopologicalSpace E]
  {p : E →* AdelicGL K r} {B : BlockShape r} {n : ℕ}
  {s : RationalGL K r →* E} {hs : p.comp s = AdelicGL.rational K r}
  {V : ∀ i : Fin B.length, Submodule ℂ (coveredBlock p B i → ℂ)}
  {φ : coveredLevi p B → ℂ}

local notation "H" => coveredLeviRationalPowerSubgroup p B n s hs
local notation "Hᵢ" => fun i => coveredBlockRationalPowerSubgroup p B n s hs i
local notation "prodH" => coveredBlockProduct p B n s hs

omit [TopologicalSpace E] in
/-- The pullback of a translated restriction of an induced function has a finite expansion
in products of functions from the original block spaces. -/
theorem exists_blockRestrictionExpansion (t : coveredLevi p B)
    (ht : (fun h : H => φ (h.val * t)) ∈ metaplecticTensorRestriction p B n s hs V) :
    ∃ c : (∀ i, V i) →₀ ℂ, ∀ h : ∀ i, Hᵢ i,
      φ ((prodH h).val * t) = ∑ j : c.support, c j.val * ∏ i, (j.val i).val (h i).val := by
  classical
  let g (j : ∀ i, V i) (h : ∀ i, Hᵢ i) : ℂ := ∏ i, (j i).val (h i).val
  have hg : blockRestrictionTensor p B n s hs V ≤ Submodule.span ℂ (Set.range g) := by
    apply Submodule.span_le.mpr
    rintro F ⟨f, hf, rfl⟩
    have hpre (i : Fin B.length) : ∃ a : V i, (fun x : Hᵢ i => a.val x.val) = f i := by
      obtain ⟨a, ha, heq⟩ := hf i
      exact ⟨⟨a, ha⟩, heq⟩
    choose a ha using hpre
    apply Submodule.subset_span
    refine ⟨a, funext fun h => ?_⟩
    exact Finset.prod_congr rfl fun i _ => congrFun (ha i) (h i)
  obtain ⟨c, hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp (hg ht)
  refine ⟨c, fun h => ?_⟩
  have heq := congrFun hc h
  change (∑ j ∈ c.support, c j • g j) h = φ ((prodH h).val * t) at heq
  rw [← heq, Finset.sum_apply, ← Finset.sum_attach]
  simp only [Finset.univ_eq_attach, Pi.smul_apply, smul_eq_mul, g]

/-- Fixed finite representatives, coefficients, and block evaluation points compute all
ordered block derivatives. Each block evaluation point has height bounded by a fixed
multiple of the height of the original point. -/
theorem exists_inducedDerivativeExpansion [IsTopologicalGroup E]
    (hr : 0 < r) (hn : 0 < n) (hp : IsLocalHomeomorph p) (hps : Function.Surjective p)
    (hmul : ∀ h h' : ∀ i, Hᵢ i, prodH (h * h') = prodH h * prodH h')
    (hsurj : Function.Surjective prodH)
    (hV : ∀ i (g : V i), IsArchimedeanSmooth (coveredBlockProjection p B i) g.val)
    (hφ : φ ∈ metaplecticInducedFunctions p B n s hs V) :
    ∃ (C : ℝ) (T : Finset (coveredLevi p B)) (t : coveredLevi p B → T)
      (c : T → (∀ i, V i) →₀ ℂ) (x : ∀ i, coveredLevi p B → coveredBlock p B i),
      0 ≤ C ∧
      (∀ m i, AdelicMatrixHeight.height K (B.size i) (coveredBlockProjection p B i (x i m)) ≤
        C * AdelicMatrixHeight.height K r (coveredLeviProjection p B m)) ∧
      ∀ (D : ∀ i, EnvelopingAlgebra K (B.size i)) m,
        envelopingDerivative (coveredLeviProjection p B) (orderedBlockEnveloping B D) φ m =
          ∑ j : (c (t m)).support, c (t m) j.val * ∏ i,
            envelopingDerivative (coveredBlockProjection p B i) (D i) (j.val i).val (x i m) := by
  classical
  obtain ⟨_, hlevel, hsmooth, hres⟩ := (mem_leviInducedFunctions _ _ _).mp hφ
  obtain ⟨C, hC, T, hT, hdec⟩ :=
    exists_finiteRepresentatives_coveredLevi (s := s) (hs := hs) hr hn hp.isOpenMap hps hlevel
  choose t ht h k hdec hk hkφ hheight using hdec
  choose u hu using fun m => hsurj (h m)
  choose c hc using fun t : T => exists_blockRestrictionExpansion t.val (hres t.val)
  refine ⟨C, T, fun m => ⟨t m, ht m⟩, c, fun i m => (u m i).val, hC, ?_, ?_⟩
  · intro m i
    let b (i : Fin B.length) := coveredBlockProjection p B i (u m i).val
    have hB := AdelicMatrixHeight.height_leviProjection_le B K (B.leviInParabolic (Adeles K) b) i
    rw [B.leviProjection_section, B.leviInParabolic_val, ← projection_coveredBlockProduct, hu m] at hB
    exact hB.trans (hheight m)
  · intro D m
    let tₘ : T := ⟨t m, ht m⟩
    let J := (c tₘ).support
    change _ = ∑ j : J, c tₘ j.val * ∏ i,
      envelopingDerivative (coveredBlockProjection p B i) (D i) (j.val i).val (u m i).val
    obtain ⟨f, hf⟩ := hsmooth m
    choose g hg using fun (j : J) i => hV i (j.val i) (u m i).val
    have htk : AdelicGL.infinite K r (p (t m * k m : coveredLevi p B)) = 1 := by
      rw [Subgroup.coe_mul, map_mul, map_mul, hT _ (ht m), hk m, mul_one]
    have hm : m = (prodH (u m)).val * tₘ.val * k m := by rw [hu m]; exact hdec m
    have hf' : IsArchimedeanSlice (coveredLeviProjection p B) φ
        ((prodH (u m)).val * tₘ.val * k m) f.val := hm ▸ hf
    have hslice := inducedLeviSlice_eventuallyEq hp hn hmul (u m) tₘ.val (k m)
      htk (hkφ m) hf' (fun j : J => c tₘ j.val) (fun j i => (j.val i).val) (hc tₘ) g hg
    rw [envelopingDerivative_eq_of_leviSlice hp.isOpenMap (orderedBlockEnveloping_mem K B D) hf,
      orderedBlockEnveloping_action_at_one B D (fun j : J => c tₘ j.val) g hslice]
    exact Finset.sum_congr rfl fun j _ => congrArg (c tₘ j.val * ·)
      (Finset.prod_congr rfl fun i _ =>
        (envelopingDerivative_eq_of_slice (coveredBlockProjection_isOpenMap hp.isOpenMap i)
          (D i) (hg j i)).symm)

end Langlands.Covering.GenuineAutomorphic
