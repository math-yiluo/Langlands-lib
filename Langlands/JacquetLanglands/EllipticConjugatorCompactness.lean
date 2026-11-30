import Langlands.JacquetLanglands.RegularElliptic
import Langlands.BaseChange.FiniteAlgebraUnits
import Langlands.LinearAlgebra.JordanChevalleyFunctoriality
import Langlands.LocalField.LocalFieldData
import Langlands.Group.GL.LocalFieldTopology
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! # Compactness of conjugators modulo scalars on the regular elliptic locus -/

noncomputable section

namespace Langlands.JacquetLanglands

open Matrix Set Topology _root_.Polynomial

universe u

private theorem isUnit_of_elliptic_intertwiner {F : Type u} [Field F] {n : ℕ}
    {a b m : Matrix (Fin n) (Fin n) F} (ha : Irreducible a.charpoly) (hm : m ≠ 0)
    (he : a * m = m * b) : IsUnit m := by
  classical
  let t := m.toLin'
  let L := LinearMap.range t
  have hL : ∀ x ∈ L, a.toLin' x ∈ L := by
    rintro _ ⟨v, rfl⟩
    exact ⟨b.toLin' v, by
      change m.toLin' (b.toLin' v) = a.toLin' (m.toLin' v)
      rw [← Matrix.toLin'_mul_apply, ← Matrix.toLin'_mul_apply, he]⟩
  have hLne : L ≠ ⊥ := by
    intro h
    exact hm (Matrix.toLin'.injective (by simpa only [map_zero] using LinearMap.range_eq_bot.mp h))
  let : Nontrivial L := Submodule.nontrivial_iff_ne_bot.mpr hLne
  let r := a.toLin'.restrict hL
  have hAnn : aeval r a.charpoly = 0 := by
    have he' : a.toLin'.comp L.subtype = L.subtype.comp r := rfl
    have hp := Langlands.LinearAlgebra.aeval_intertwines L.subtype he' a.charpoly
    have hp₀ : aeval a.toLin' a.charpoly = 0 := by
      rw [← Matrix.charpoly_toLin']
      exact LinearMap.aeval_self_charpoly a.toLin'
    rw [hp₀, LinearMap.zero_comp] at hp
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    exact (LinearMap.congr_fun hp x).symm
  have hAssoc : Associated a.charpoly (minpoly F r) :=
    (ha.dvd_iff.mp (minpoly.dvd F r hAnn)).resolve_left (minpoly.not_isUnit F r)
  have hnL : n ≤ Module.finrank F L := by
    calc
      n = a.charpoly.natDegree := by simp
      _ ≤ (minpoly F r).natDegree :=
        a.charpoly_monic.natDegree_le_of_dvd (minpoly.ne_zero (Algebra.IsIntegral.isIntegral r))
          hAssoc.dvd
      _ ≤ r.charpoly.natDegree :=
        (minpoly.monic (Algebra.IsIntegral.isIntegral r)).natDegree_le_of_dvd
          r.charpoly_monic.ne_zero (minpoly.dvd F r (LinearMap.aeval_self_charpoly r))
      _ = Module.finrank F L := LinearMap.charpoly_natDegree r
  have hLtop : L = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have htop : Module.finrank F (Fin n → F) = n := by simp
    rw [htop]
    exact le_antisymm (L.finrank_le.trans htop.le) hnL
  have ht : Function.Surjective t := LinearMap.range_eq_top.mp hLtop
  exact Matrix.isUnit_toLin'_iff.mp ((Module.End.isUnit_iff _).mpr
    ⟨LinearMap.injective_iff_surjective.mpr ht, ht⟩)

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (n : ℕ)

open ValuativeRel WithZeroTopology

/-- Conjugators taking a point of a compact regular elliptic set into another compact
set have representatives in a fixed compact set after multiplication by scalars. -/
theorem exists_isCompact_ellipticConjugators (hn : 0 < n)
    (U K : Set (GeneralLinear n F)) (hU : IsCompact U) (hK : IsCompact K)
    (hell : ∀ g ∈ U, IsRegularElliptic g) :
    ∃ C : Set (GeneralLinear n F), IsCompact C ∧
      ∀ (g x : GeneralLinear n F), g ∈ U → x⁻¹ * g * x ∈ K →
        ∃ z : Fˣ, GeneralLinear.scalar z * x ∈ C := by
  classical
  let : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let : T2Space F := LocalFieldTopology.t2Space F
  let M := Matrix (Fin n) (Fin n) F
  let G := GeneralLinear n F
  let v := valuation F
  let T : Set M :=
    (Set.univ.pi fun _ => Set.univ.pi fun _ => {c : F | v c ≤ 1}) ∩
      ⋃ p : Fin n × Fin n, {m : M | v (m p.1 p.2) = 1}
  have hT : IsCompact T := by
    refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ =>
      IsNonarchimedeanLocalField.isCompact_closedBall F 1).inter_right
      (isClosed_iUnion_of_finite fun p => ?_)
    exact (isClosed_singleton.preimage IsValuativeTopology.continuous_valuation).preimage
      ((continuous_apply p.2 : Continuous (fun a : Fin n → F => a p.2)).comp
        (continuous_apply p.1 : Continuous (fun m : M => m p.1)))
  let S := (U ×ˢ (K ×ˢ T)) ∩ {p : G × G × M | p.1.val * p.2.2 = p.2.2 * p.2.1.val}
  have hS : IsCompact S := (hU.prod (hK.prod hT)).inter_right (isClosed_eq
    ((Units.continuous_val.comp continuous_fst).mul (continuous_snd.comp continuous_snd))
    ((continuous_snd.comp continuous_snd).mul
      (Units.continuous_val.comp (continuous_fst.comp continuous_snd))))
  let D := (Prod.snd ∘ Prod.snd) '' S
  have hD : IsCompact D := hS.image (continuous_snd.comp continuous_snd)
  have hunit (m : M) (hm : m ∈ D) : IsUnit m := by
    obtain ⟨⟨g, h, m⟩, ⟨⟨hg, -, hmT⟩, hgm⟩, rfl⟩ := hm
    refine isUnit_of_elliptic_intertwiner (hell g hg).2 ?_ hgm
    obtain ⟨p, hp⟩ := Set.mem_iUnion.mp hmT.2
    intro hz
    change m = 0 at hz
    change v (m p.1 p.2) = 1 at hp
    rw [hz, Matrix.zero_apply, map_zero] at hp
    exact zero_ne_one hp
  let C := (Units.val : G → M) ⁻¹' D
  have : Module.Finite F M := inferInstanceAs (Module.Finite F (Fin n → Fin n → F))
  have : IsModuleTopology F M := inferInstanceAs (IsModuleTopology F (Fin n → Fin n → F))
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F) (A := M)
  refine ⟨C, hval.isEmbedding.isInducing.isCompact_preimage' hD
    hunit, fun g x hg hx => ?_⟩
  have hxne : x.val ≠ 0 := x.ne_zero
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hxne
  obtain ⟨j, hj⟩ := Function.ne_iff.mp hi
  obtain ⟨p, -, hp⟩ := Finset.exists_max_image Finset.univ
    (fun p : Fin n × Fin n => v (x.val p.1 p.2)) ⟨(i, j), Finset.mem_univ _⟩
  have hp₀ : x.val p.1 p.2 ≠ 0 := by
    intro heq
    have hz := hp (i, j) (Finset.mem_univ _)
    rw [heq, map_zero] at hz
    exact (map_ne_zero v).mpr hj (le_antisymm hz zero_le)
  let z : Fˣ := (Units.mk0 _ hp₀)⁻¹
  let y : G := GeneralLinear.scalar z * x
  have hy : y.val = (z : F) • x.val := by
    change Matrix.scalar _ (z : F) * x.val = _
    rw [Matrix.scalar_apply, Matrix.smul_eq_diagonal_mul]
  have hentry (a b : Fin n) :
      v (y.val a b) = (v (x.val p.1 p.2))⁻¹ * v (x.val a b) := by
    rw [hy, Matrix.smul_apply, smul_eq_mul, map_mul]
    change v ((x.val p.1 p.2)⁻¹) * _ = _
    rw [map_inv₀]
  have hyT : y.val ∈ T := by
    refine ⟨fun a _ b _ => ?_, Set.mem_iUnion.mpr ⟨p, ?_⟩⟩
    · change v (y.val a b) ≤ 1
      rw [hentry]
      exact (inv_mul_le_one₀ (pos_iff_ne_zero.mpr ((map_ne_zero v).mpr hp₀))).mpr
        (hp (a, b) (Finset.mem_univ _))
    · change v (y.val p.1 p.2) = 1
      rw [hentry, inv_mul_cancel₀ ((map_ne_zero v).mpr hp₀)]
  refine ⟨z, ⟨(g, x⁻¹ * g * x, y.val), ⟨⟨hg, hx, hyT⟩, ?_⟩, rfl⟩⟩
  change g.val * y.val = y.val * (x⁻¹ * g * x).val
  have he : g.val * x.val = x.val * (x⁻¹ * g * x).val :=
    congrArg Units.val (show g * x = x * (x⁻¹ * g * x) by group)
  rw [hy, mul_smul_comm, smul_mul_assoc, he]

end Langlands.JacquetLanglands
