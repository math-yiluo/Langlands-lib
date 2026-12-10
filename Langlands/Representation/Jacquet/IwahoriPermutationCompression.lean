import Langlands.BaseChange.CyclicIwahoriSimpleCosets
import Langlands.BushnellKutzko.TypeJacquetCompression
import Langlands.Group.GL.PositiveIntertwiningSpherical
import Langlands.Group.GL.UpperBruhatBoundaryProof

/-!
# Compression by a permutation at Iwahori level

The rank-one double coset calculation and ascent factorization imply
injectivity on the Iwahori-fixed vectors of any smooth complex representation.
-/

noncomputable section

open ValuativeRel Langlands.GeneralLinear Langlands.BaseChange
open Langlands.BaseChange.CyclicIwahoriSimpleCosets
open Langlands.BushnellKutzko.SplitTypeJacquet
open scoped Classical

namespace Langlands.Jacquet

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m : ℕ} {π : 𝒪[F]} (hπ : Irreducible π)

local notation "G" => GeneralLinear (m + 1) F
local notation "W" => Equiv.Perm (Fin (m + 1))
local notation "P" => GeneralLinear.permutation (m + 1) F
local notation "B₀" => BlockShape.singletons (m + 1)
local notation "I" => rotationParahoric hπ B₀
local notation "hI" => isCompact_rotationParahoric hπ B₀

private theorem upper_transvection_mem_iwahori {i j : Fin (m + 1)}
    (hij : i < j) (c : 𝒪[F]) : transvectionUnit i j hij.ne (c : F) ∈ I := by
  let g := integralTransvection hij.ne c
  apply (red_mem_parabolic_iff (B := B₀) g).mp
  apply (BlockShape.singletons_mem_parabolic_iff _ _).mpr
  rw [red_integralTransvection]
  exact UpperTriangularMaximalSolvable.transvection_mem_upper hij _

private theorem diagonal_mem_iwahori (d : Fin (m + 1) → Fˣ)
    (hd : ∀ i, valuation F (d i : F) = 1) : Iwasawa.diagonalUnits d ∈ I := by
  let g : Kint F m := ⟨Iwasawa.diagonalUnits d, Iwasawa.diagonalUnits_mem (valuation F) d hd⟩
  apply (red_mem_parabolic_iff (B := B₀) g).mp
  apply (BlockShape.singletons_mem_parabolic_iff _ _).mpr
  intro i j hij
  have hne : i ≠ j := hij.ne'
  rw [red_apply_eq_zero_iff]
  change valuation F ((Iwasawa.diagonalUnits d).val i j) < 1
  simp [Iwasawa.diagonalUnits_val, Matrix.diagonal_apply_ne _ hne]

variable {V : Type v} [AddCommGroup V] [Module ℂ V]
variable (ρ : Representation ℂ (GL (Fin (m + 1)) F) V)
variable (hρ : IsSmooth ρ)

local instance : Fintype 𝓀[F] := Fintype.ofFinite _

private theorem simple_compression_sum {i j : Fin (m + 1)} (hij : j.val = i.val + 1)
    (x : fixedVectors ρ (I).toSubgroup) :
    compressionMap ρ hρ I hI (P (Equiv.swap i j)) x.val = (Fintype.card 𝓀[F] : ℂ)⁻¹ •
      ∑ a : 𝓀[F], ρ ((simpleCosetRep hπ (by omega : i < j) a : G) *
        P (Equiv.swap i j)) x.val := by
  have hlt : i < j := by omega
  let s := P (Equiv.swap i j)
  let S := conjIntersectionSubgroup I s
  let e : 𝓀[F] ≃ I ⧸ S := simpleCosetEquiv hπ hij
  let : Fintype (I ⧸ S) := Fintype.ofEquiv 𝓀[F] e
  rw [compressionMap_apply, averageMap_rho_eq_sum ρ hρ I hI s x.property,
    ← Fintype.card_congr e]
  congr 1
  symm
  refine Fintype.sum_equiv e _ _ fun a => ?_
  obtain ⟨l, hl⟩ := QuotientGroup.mk_out_eq_mul S (simpleCosetRep hπ hlt a)
  change ρ ((simpleCosetRep hπ hlt a : G) * s) x.val =
    ρ ((((QuotientGroup.mk (simpleCosetRep hπ hlt a) : I ⧸ S).out : I) : G) * s) x.val
  let k : I := ⟨s⁻¹ * ((l.val : I) : G) * s, l.property⟩
  rw [hl]
  have hk : (↑(simpleCosetRep hπ hlt a * l.val) : G) * s =
      ((simpleCosetRep hπ hlt a : G) * s) * k.val := by
    change (simpleCosetRep hπ hlt a : G) * (l.val : G) * s =
      ((simpleCosetRep hπ hlt a : G) * s) * (s⁻¹ * (l.val : G) * s)
    group
  have hfix : ρ k.val x.val = x.val := x.property ⟨k, k.property⟩
  simp only [hk, map_mul, Module.End.mul_apply, hfix]

private theorem simple_compression_injective {i j : Fin (m + 1)} (hij : j.val = i.val + 1) :
    Function.Injective (compressedAction ρ hρ I hI (P (Equiv.swap i j))) := by
  refine (injective_iff_map_eq_zero (compressedAction ρ hρ I hI
    (P (Equiv.swap i j))).toAddMonoidHom).mpr fun x hx₀ => ?_
  have hlt : i < j := by omega
  let s := P (Equiv.swap i j)
  let C := compressionMap ρ hρ I hI
  let y (a : 𝓀[F]) := (simpleCosetRep hπ hlt a : G)
  have hs : s⁻¹ = s := by simp [s]
  have hss : s * s = 1 := hs ▸ inv_mul_cancel s
  have hx : C s x.val = 0 := congrArg Subtype.val hx₀
  have hterm (a : 𝓀[F]) : C s (ρ (y a * s) x.val) = if a = 0 then x.val else 0 := by
    change Compact.averageMap ρ hρ I hI (ρ s (ρ (y a * s) x.val)) = _
    have hmul : ρ s (ρ (y a * s) x.val) = ρ (s * y a * s) x.val := by
      rw [mul_assoc, map_mul ρ s (y a * s), Module.End.mul_apply]
    rw [hmul]
    split_ifs with ha
    · subst a
      have hzero : y 0 = 1 := by
        apply Units.ext
        change Matrix.transvection i j ((IntegralReduction.residueSection _ (0 : 𝓀[F]) :
          𝒪[F]) : F) = 1
        rw [IntegralReduction.residueSection_zero, Subring.coe_zero, Matrix.transvection_zero]
      rw [hzero, mul_one, hss, map_one, Module.End.one_apply]
      exact Compact.averageMap_id ρ hρ I hI x.val x.property
    · let c : 𝒪[F] := IntegralReduction.residueSection _ a
      have hc : (c : F) ≠ 0 := by
        intro hz
        have he : c = 0 := Subtype.ext hz
        have hres := IntegralReduction.residue_residueSection (𝒪[F]) a
        change IsLocalRing.residue _ c = a at hres
        rw [he, map_zero] at hres
        exact ha hres.symm
      have hval : valuation F (c : F) = 1 := by
        apply le_antisymm c.property
        apply le_of_not_gt
        intro h
        have hres := (residue_eq_zero_iff_val c.property).mpr h
        change IsLocalRing.residue _ c = 0 at hres
        rw [show IsLocalRing.residue _ c = a from
          IntegralReduction.residue_residueSection _ a] at hres
        exact ha hres
      let k := transvectionUnit i j hlt.ne (c : F)⁻¹
      let l := transvectionUnit j i hlt.ne.symm (c : F)⁻¹
      let d : Fin (m + 1) → Fˣ := fun r => if r = i then -(Units.mk0 (c : F) hc)⁻¹
        else if r = j then Units.mk0 (c : F) hc else 1
      have hk : k ∈ I := by
        apply upper_transvection_mem_iwahori hπ hlt
          ⟨(c : F)⁻¹, by rw [Valuation.mem_integer_iff, map_inv₀, hval, inv_one]⟩
      have hd : Iwasawa.diagonalUnits d ∈ I := by
        apply diagonal_mem_iwahori hπ
        intro r
        dsimp only [d]
        split_ifs <;> simp [hval]
      have hfct : s⁻¹ * y a = k * Iwasawa.diagonalUnits d * l :=
        PositiveSpherical.permutation_inv_mul_transvectionUnit hij.symm hc
      have hconj : s * l * s⁻¹ = k := by
        dsimp only [s, l, k]
        rw [UpperTriangularMaximalSolvable.permutation_conjugate_transvection]
        simp
      have hlk : l * s = s * k := by
        calc l * s = s⁻¹ * (s * l * s⁻¹) * (s * s) := by group
          _ = s * k := by rw [hconj, hss, mul_one, hs]
      have hprod : s * y a * s = (k * Iwasawa.diagonalUnits d) * s * k := by
        calc s * y a * s = (s⁻¹ * y a) * s := by rw [hs]
          _ = _ := by rw [hfct, mul_assoc (k * Iwasawa.diagonalUnits d), hlk, ← mul_assoc]
      have hfix : ρ k x.val = x.val := x.property ⟨k, hk⟩
      rw [hprod, map_mul, Module.End.mul_apply, hfix,
        map_mul, Module.End.mul_apply, averageMap_apply_of_mem ρ hρ I hI (mul_mem hk hd)]
      exact hx
  have hsum := congrArg (C s) (simple_compression_sum hπ ρ hρ hij x)
  change C s (C s x.val) = _ at hsum
  rw [hx, map_zero, map_smul, map_sum] at hsum
  change 0 = (Fintype.card 𝓀[F] : ℂ)⁻¹ • ∑ a : 𝓀[F], C s (ρ (y a * s) x.val) at hsum
  simp only [hterm, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hsum
  apply Subtype.ext
  exact (smul_eq_zero.mp hsum.symm).resolve_left
    (inv_ne_zero (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))

private theorem compressionMap_mul_permutation_swap {i j : Fin (m + 1)}
    (hij : j.val = i.val + 1) (w : W) (hw : w i < w j)
    (x : V) (hx : x ∈ fixedVectors ρ (I).toSubgroup) :
    compressionMap ρ hρ I hI (P w * P (Equiv.swap i j)) x =
      compressionMap ρ hρ I hI (P w) (compressionMap ρ hρ I hI (P (Equiv.swap i j)) x) := by
  have hlt : i < j := by omega
  let s := P (Equiv.swap i j)
  symm
  apply compressionMap_mul_of_factor ρ hρ I hI (P w) s _ x hx
  intro g hg
  let gI : I := ⟨g, hg⟩
  obtain ⟨a, ha⟩ := (simpleCosetEquiv hπ hij).surjective
    (QuotientGroup.mk gI : I ⧸ conjIntersectionSubgroup I s)
  change QuotientGroup.mk (simpleCosetRep hπ hlt a) =
    (QuotientGroup.mk gI : I ⧸ conjIntersectionSubgroup I s) at ha
  have hl := QuotientGroup.eq.mp ha
  let u := (simpleCosetRep hπ hlt a : G)
  refine ⟨u, u⁻¹ * g, by group, ?_, hl⟩
  change P w * transvectionUnit i j hlt.ne ((IntegralReduction.residueSection _ a :
    𝒪[F]) : F) * (P w)⁻¹ ∈ I
  rw [UpperTriangularMaximalSolvable.permutation_conjugate_transvection]
  exact upper_transvection_mem_iwahori hπ hw _

private theorem exists_adjacent_descent (w : W) (hw : w ≠ 1) :
    ∃ i j : Fin (m + 1), j.val = i.val + 1 ∧ w j < w i := by
  by_contra! h
  have hwmono : StrictMono w := Fin.strictMono_iff_lt_succ.mpr fun i =>
    lt_of_le_of_ne (h i.castSucc i.succ rfl) (w.injective.ne (by
      intro hi
      have := congrArg Fin.val hi
      simp at this))
  let f : Fin (m + 1) →o Fin (m + 1) := ⟨w, hwmono.monotone⟩
  apply hw
  exact Equiv.ext fun i => DFunLike.congr_fun
    (OrderHom.eq_id_of_injective f w.injective) i

/-- Every finite permutation matrix acts by injective compression on the standard
Iwahori fixed space. -/
theorem compressedAction_permutation_injective (w : W) :
    Function.Injective (compressedAction ρ hρ I hI (P w)) := by
  let C := compressionMap ρ hρ I hI
  induction w using (measure (permutationInversionCount (m + 1))).wf.induction with
  | h w ih =>
    by_cases hw : w = 1
    · subst w
      rw [map_one, compressedAction_one]
      exact fun _ _ h => h
    obtain ⟨i, j, hij, hdesc⟩ := exists_adjacent_descent w hw
    let s := Equiv.swap i j
    let w' := w * s
    have hasc : w' i < w' j := by simpa [w', s, Equiv.Perm.mul_apply] using hdesc
    have he : w' * s = w := by simp [w', s, mul_assoc]
    have hlt := UpperBruhatBoundary.permutationInversionCount_lt_mul_swap w'
      (by omega : i < j) hasc
    change permutationInversionCount (m + 1) w' < permutationInversionCount (m + 1) (w' * s)
      at hlt
    rw [he] at hlt
    have hw' := ih w' hlt
    rw [← he, map_mul]
    intro x y h
    apply simple_compression_injective hπ ρ hρ hij
    apply hw'
    apply Subtype.ext
    have h' := congrArg Subtype.val h
    change C (P w' * P s) x.val = C (P w' * P s) y.val at h'
    rw [compressionMap_mul_permutation_swap hπ ρ hρ hij w' hasc x.val x.property,
      compressionMap_mul_permutation_swap hπ ρ hρ hij w' hasc y.val y.property] at h'
    exact h'

end Langlands.Jacquet
