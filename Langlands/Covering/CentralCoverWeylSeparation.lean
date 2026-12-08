import Langlands.Covering.CentralCoverPowerSplitting
import Langlands.Global.IntertwiningDifference.WeylSeparation

/-! # A covering translation point separating Weyl double cosets -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (innerAdelicPoint)

/-- In the normalizer case, one can lift a positive torus point that separates
the Weyl double cosets by the source height pairing and commutes with the entire
preimage of the target Levi. -/
def CoverWeylSeparationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G P M Q M' : GroupScheme (Spec (CommRingCat.of F)))
    (A : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffine G.X.left] [IsAffine P.X.left]
    (p : P ⟶ G) [IsClosedImmersion p.hom.hom.left] (l : M ⟶ P) (a : A.toGrp ⟶ M)
    (r : ParabolicRootPresentation p l a), IsConnectedReductive G → IsSplitTorus A.toGrp →
    ∀ (q : Q ⟶ G) (l' : M' ⟶ Q)
      (n : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (c : M' ⟶ M),
      n ∈ normalizerPoints r.data.i → IsWeylConjugation p l q l' n c →
    ∀ (E : Type v) [Group E] [TopologicalSpace E] (π : E →* AdelicGroupPoints F G),
      IsFiniteCentralCovering π →
    ∃ (mu : RealCharacterParameter F P) (t : AdelicGroupPoints F r.data.T.toGrp) (b : E),
      t ∈ PositiveRealTorus.intrinsicSubgroup F r.data.T ∧
      π b = map F r.data.T.toGrp G r.data.i t ∧
      (∀ (m' : AdelicGroupPoints F M') (g : E),
        π g = map F M' G (l' ≫ q) m' → Commute b g) ∧
      ∀ w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X, w ∈ normalizerPoints r.data.i →
        (¬ ∃ x ∈ rationalImage F q, ∃ y ∈ rationalImage F p,
          innerAdelicPoint F G w = x * innerAdelicPoint F G n * y) →
        ∀ y y₀ : AdelicGroupPoints F P,
          map F P G p y = (innerAdelicPoint F G w)⁻¹ * π b * innerAdelicPoint F G w →
          map F P G p y₀ = (innerAdelicPoint F G n)⁻¹ * π b * innerAdelicPoint F G n →
          realParameterPairing F P mu (characterLog F P y - characterLog F P y₀) ≠ 0

theorem coverWeylSeparation : CoverWeylSeparationStatement.{u, v} := by
  intro F _ _ G P M Q M' A _ _ _ _ p _ l a r hG hA q l' n c hn hw E _ _ π hπ
  obtain ⟨mu, t, ht, hcent, hsep⟩ := r.exists_separating_torusPoint hG hA hn hw
  let k := Nat.card π.ker
  let : Finite π.ker := hπ.finite_ker.to_subtype
  have hk : 0 < k := Nat.card_pos
  have hker (z : E) (hz : z ∈ π.ker) : z ^ k = 1 :=
    orderOf_dvd_iff_pow_eq_one.mp (π.ker.orderOf_dvd_natCard hz)
  let tG := map F r.data.T.toGrp G r.data.i t
  obtain ⟨b₀, hb₀⟩ := hπ.surjective tG
  have hb : π (b₀ ^ k) = tG ^ k := by rw [map_pow, hb₀]
  refine ⟨mu, t ^ k, b₀ ^ k, Subgroup.pow_mem _ ht _, hb.trans (map_pow _ _ _).symm, ?_, ?_⟩
  · intro m' g hg
    have hproj : π (g * b₀ * g⁻¹) = π b₀ := by
      rw [map_mul, map_mul, map_inv, hb₀, hg, ← hcent m', mul_inv_cancel_right]
    have heq := pow_eq_of_map_eq_of_central_kernel k π hπ.ker_le_center hker hproj
    have hpow : (g * b₀ * g⁻¹) ^ k = g * b₀ ^ k * g⁻¹ := (map_pow (MulAut.conj g) b₀ k).symm
    rw [hpow] at heq
    exact (eq_mul_of_mul_inv_eq heq).symm
  intro w hnorm hnot y y₀ hy hy₀
  have hM : IsClosedSubgroup (l ≫ p) :=
    r.isCompatible.levi.isClosedSubgroup.comp (inferInstance : IsClosedImmersion p.hom.hom.left)
  let : IsClosedImmersion (l ≫ p).hom.hom.left := hM
  have hrep : (standardLevi r.data.i r.data.ν r.data.J).IsRepresentedBy (l ≫ p) :=
    ⟨Over.mono_of_mono_left _, r.isCompatible.levi_eq⟩
  let τ := standardLeviTorusFactor r.data.i r.data.ν r.data.J hrep
  have hτ : (τ ≫ l) ≫ p = r.data.i :=
    (Category.assoc _ _ _).trans (standardLeviTorusFactor_comp _ _ _ hrep)
  have hSource (s : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
      (hs : s ∈ normalizerPoints r.data.i) :
      ∃ z : AdelicGroupPoints F P,
        map F P G p z = (innerAdelicPoint F G s)⁻¹ * tG * innerAdelicPoint F G s := by
    obtain ⟨f, hf⟩ := (show s⁻¹ ∈ normalizerPoints r.data.i from inv_mem hs)
    have hsInv : innerAdelicPoint F G s⁻¹ = (innerAdelicPoint F G s)⁻¹ :=
      G.constantPoint_inv s _
    have h := conj_map_of_isNormalizingPoint hf t
    rw [hsInv, inv_inv] at h
    refine ⟨map F r.data.T.toGrp P (τ ≫ l)
      (map F r.data.T.toGrp r.data.T.toGrp (CommGroupScheme.groupHom f.hom) t), ?_⟩
    rw [← map_comp_apply_of_hom, hτ]
    exact h.symm
  obtain ⟨z, hz⟩ := hSource w hnorm
  obtain ⟨z₀, hz₀⟩ := hSource n hn
  have hpoint (s : AdelicGroupPoints F G) (x z : AdelicGroupPoints F P)
      (hx : map F P G p x = s⁻¹ * π (b₀ ^ k) * s)
      (hz : map F P G p z = s⁻¹ * tG * s) : x = z ^ k := by
    apply (isClosedEmbedding_map F P G p).injective
    rw [hx, hb, map_pow, hz]
    simpa only [MulAut.conj_apply, inv_inv] using map_pow (MulAut.conj s⁻¹) tG k
  have hlog (u : AdelicGroupPoints F P) (j : ℕ) :
      characterLog F P (u ^ j) = j • characterLog F P u := by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ, characterLog_mul, ih, succ_nsmul]
  rw [hpoint _ _ _ hy hz, hpoint _ _ _ hy₀ hz₀, hlog, hlog, ← nsmul_sub, map_nsmul, nsmul_eq_mul]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr hk.ne') (hsep w hnorm hnot z z₀ hz hz₀)

end Langlands.Covering.CentralCover
