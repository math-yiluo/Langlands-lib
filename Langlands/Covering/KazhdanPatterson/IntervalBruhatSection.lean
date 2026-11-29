import Langlands.Covering.KazhdanPatterson.DeterminantBruhatFactors
import Langlands.Covering.KazhdanPatterson.IntervalTorusLifts

/-! # Bruhat section comparison for a single coordinate block -/

namespace Langlands.KazhdanPatterson

open Matrix (SpecialLinearGroup)
open GeneralLinear (determinant)

variable {F : Type*} [Field F]

/-- The determinant character for the central correction contributed by skipped positions. -/
def intervalBruhatCorrection {A : Type*} [CommGroup A] (a r s : ℕ) (χ : Fˣ →* A) :
    GeneralLinear r F →* A :=
  (powMonoidHom (s - (a + r))).comp (χ.comp determinant)

/-- Evaluate the canonical section on specified upper-unipotent, diagonal and Weyl factors. -/
theorem powerBruhatSection_factors {n : ℕ} {W : Type*} [Group W]
    {q : W →* SpecialLinearGroup (Fin (n + 1)) F} (e : ℕ) (he : (e : F) ≠ 0)
    (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)
    (u : slUpperUnipotent (n + 1) F) (t : slDiagonalTorus n F) (w : Equiv.Perm (Fin (n + 1)))
    (v : slUpperUnipotent (n + 1) F) :
    let L := powerBruhatLiftData e hq he hc hk
    let M := powerMonomialLiftData e hq he
    L.sectionMap (u.val * t.val * weylMatrix w * v.val) =
      L.unipotent u * (M.torusLift t * M.weylLift w) * L.unipotent v := by
  let L := powerBruhatLiftData e hq he hc hk
  let M := powerMonomialLiftData e hq he
  let factors : BruhatFactors (u.val * t.val * weylMatrix w * v.val) :=
    ⟨u, slMonomialWeylEquiv (t, w), v, by rw [slMonomialWeylEquiv_apply_val, mul_assoc u.val]⟩
  change L.sectionMap _ = _
  rw [L.sectionMap_eq factors]
  change L.unipotent u * M.monomialLift (slMonomialWeylEquiv (t, w)) * L.unipotent v = _
  rw [MonomialLiftData.monomialLift, Equiv.symm_apply_apply]

variable {r s : ℕ} {W V : Type*} [Group W] [Group V]
  {p : W →* SpecialLinearGroup (Fin (r + 2)) F} {q : V →* SpecialLinearGroup (Fin (s + 1)) F}
  (a : ℕ) (h : a + (r + 1) ≤ s) (lift : W →* V)
  (hlift : q.comp lift = (slCoordinateEmbedding (determinantCoordinateEmbedding
    (intervalCoordinateEmbedding a h))).comp p)
  (e : ℕ) (he : (e : F) ≠ 0) (hp : Function.Surjective p) (hq : Function.Surjective q)
  (hcp : p.ker ≤ Subgroup.center W) (hkp : ∀ z ∈ p.ker, z ^ e = 1)
  (hcq : q.ker ≤ Subgroup.center V) (hkq : ∀ z ∈ q.ker, z ^ e = 1)
  (z : Fˣ → q.ker)
  (hz : ∀ i x, (powerMonomialLiftData e hq he).simpleCorootDefect i x x = z x)
  (hzlast : ∀ x, lift ((powerMonomialLiftData e hp he).simpleCorootDefect (Fin.last r) x x).val = (z x).val)

include hlift hz hzlast in
/-- The normalized Bruhat sections agree under insertion up to the central power
of the diagonal symbol on the original determinant. -/
theorem intervalBruhatSection_eq (g : GeneralLinear (r + 1) F) :
    (powerBruhatLiftData e hq he hcq hkq).sectionMap
      (determinantEmbedding (glCoordinateEmbedding (intervalCoordinateEmbedding a h) g)) =
      (z (determinant g)).val ^ (s - (a + (r + 1))) *
        lift ((powerBruhatLiftData e hp he hcp hkp).sectionMap (determinantEmbedding g)) := by
  let I := intervalCoordinateEmbedding a h
  let J := determinantCoordinateEmbedding I
  let b := determinantBruhatFactors g
  let x := (slDiagonalCorootEquiv (r + 1) F).symm b.diagonal
  let t := slDiagonalCorootEquiv s F (intervalCorootParameters a x)
  let P := powerBruhatLiftData e hp he hcp hkp
  let Q := powerBruhatLiftData e hq he hcq hkq
  let T := powerMonomialLiftData e hp he
  let S := powerMonomialLiftData e hq he
  let d := (z (determinant g)).val ^ (s - (a + (r + 1)))
  have hx : slDiagonalCorootEquiv (r + 1) F x = b.diagonal := MulEquiv.apply_symm_apply _ _
  have hxd : x (Fin.last r) = determinant g := b.lastParameter
  have ht : t.val = slCoordinateEmbedding J b.diagonal.val := by
    have h₀ := intervalTorusLift_projects a h lift hlift e he hp hq hcq hkq z hz hzlast x
    rw [hx] at h₀
    exact h₀
  have htorus : S.torusLift t = d * lift (T.torusLift b.diagonal) := by
    have h₀ := intervalTorusLift_eq a h lift hlift e he hp hq hcq hkq z hz hzlast x
    rw [hx, hxd] at h₀
    exact h₀
  let I₀ : Fin (r + 1) ↪ Fin (r + 2) := intervalCoordinateEmbedding 0 (by omega)
  let I₁ : Fin (r + 1) ↪ Fin (s + 1) := intervalCoordinateEmbedding a (by omega)
  have hI : ∀ i, J (I₀ i) = I₁ i := by
    intro i
    have h₀ : I₀ i = i.castSucc := Fin.ext (Nat.zero_add i.val)
    rw [h₀]
    exact determinantCoordinateEmbedding_castSucc I i
  let w₀ := coordinatePermutationEmbedding I₀ b.weyl
  let w₁ := coordinatePermutationEmbedding I₁ b.weyl
  have hweyl : lift (T.weylLift w₀) = S.weylLift w₁ :=
    map_intervalWeylLift 0 (by omega) a (by omega) J hI lift hlift e he hp hq hcp hkp hcq hkq b.weyl
  have hw := congrArg q hweyl
  change (q.comp lift) _ = q (S.weylLift w₁) at hw
  rw [hlift, MonoidHom.comp_apply, MonomialLiftData.weylLift_projects, MonomialLiftData.weylLift_projects] at hw
  have hJ : StrictMono J := determinantCoordinateEmbedding_strictMono I (intervalCoordinateEmbedding_strictMono a h)
  let f := slCoordinateUpperUnipotent (F := F) J hJ
  have hN (u : slUpperUnipotent (r + 2) F) : lift (P.unipotent u) = Q.unipotent (f u) :=
    map_slCoordinateUpperUnipotent_split J lift hlift e he hcq hkq hJ
      P.unipotent P.unipotent_projects Q.unipotent Q.unipotent_projects u
  have hamb : determinantEmbedding (glCoordinateEmbedding I g) =
      (f b.left).val * t.val * weylMatrix w₁ * (f b.right).val := by
    rw [determinantEmbedding_glCoordinateEmbedding, b.factorization]
    change slCoordinateEmbedding J (b.left.val * b.diagonal.val * weylMatrix w₀ * b.right.val) = _
    rw [map_mul, map_mul, map_mul, ← ht, hw]
    rfl
  change Q.sectionMap (determinantEmbedding (glCoordinateEmbedding I g)) =
    d * lift (P.sectionMap (determinantEmbedding g))
  rw [hamb, powerBruhatSection_factors, b.factorization, powerBruhatSection_factors]
  change Q.unipotent (f b.left) * (S.torusLift t * S.weylLift w₁) * Q.unipotent (f b.right) =
    d * lift (P.unipotent b.left * (T.torusLift b.diagonal * T.weylLift w₀) * P.unipotent b.right)
  rw [htorus, ← hweyl, ← hN, ← hN]
  simp only [map_mul]
  have hcent : lift (P.unipotent b.left) * d = d * lift (P.unipotent b.left) :=
    Subgroup.mem_center_iff.mp (hcq (q.ker.pow_mem (z (determinant g)).property _)) _
  simp only [← mul_assoc, hcent]

end Langlands.KazhdanPatterson
