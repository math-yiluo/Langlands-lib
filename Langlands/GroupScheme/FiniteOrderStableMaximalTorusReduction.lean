import Langlands.GroupScheme.FiniteOrderStableMaximalTorusStatement
import Langlands.GroupScheme.Absolute.AutomorphismStableBorelStatement
import Langlands.GroupScheme.SolvableFiniteOrderStableMaximalTorusProof
import Langlands.GroupScheme.Absolute.BorelMaximalTorusProof
import Langlands.GroupScheme.Rational.SolvableMaximalTorusConjugacyProof
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Reduction of the stable maximal torus to a stable Borel subgroup -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme

namespace FiniteOrderStableMaximalTorus

open SolvableFiniteOrderStableMaximalTorus

/-- An endomorphism `c` of a closed subgroup `b : B ⟶ H` that lies over an automorphism `α` of
`H` with `α ^ m = 1`, `m > 0`, is an automorphism of `B` whose `m`-th power is trivial. -/
theorem exists_aut_of_comp_eq {K : Type u} [Field K] {B H : GroupScheme (Spec (CommRingCat.of K))}
    (b : B ⟶ H) (hb : IsClosedSubgroup b) (α : Aut H) (c : B ⟶ B)
    (hc : c ≫ b = b ≫ α.asIso.hom) {m : ℕ} (hm : 0 < m) (hαm : α ^ m = 1) :
    ∃ cB : Aut B, cB.asIso.hom = c ∧ cB ^ m = 1 := by
  have : IsClosedImmersion b.hom.hom.left := hb
  have hmono : Mono b.hom.hom := Over.mono_of_mono_left _
  let e : End B := End.of c
  have he : e.asHom = c := rfl
  have hpow : ∀ n : ℕ, (e ^ n).asHom ≫ b = b ≫ (α ^ n).asIso.hom := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, End.mul_asHom, pow_succ, Aut.mul_asIso, Iso.trans_hom, Category.assoc, ih,
        ← Category.assoc, he, hc, Category.assoc]
  have hcm : (e ^ m).asHom = 𝟙 B := by
    apply cancel_of_mono b hmono
    rw [hpow m, hαm]
    simp
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  let eB : B ≅ B :=
    { hom := c
      inv := (e ^ k).asHom
      hom_inv_id := by
        rw [← he, ← End.mul_asHom, ← pow_succ, hcm]
      inv_hom_id := by
        rw [← he, ← End.mul_asHom, ← pow_succ', hcm] }
  let cB : Aut B := Aut.of eB
  have hcB : cB.asIso.hom = c := rfl
  have hpowB : ∀ n : ℕ, (cB ^ n).asIso.hom = (e ^ n).asHom := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, Aut.mul_asIso, Iso.trans_hom, ih, hcB, pow_succ, End.mul_asHom, he]
  refine ⟨cB, hcB, ?_⟩
  apply Aut.ext
  apply Iso.ext
  rw [hpowB, hcm]
  simp

end FiniteOrderStableMaximalTorus

open FiniteOrderStableMaximalTorus in
/-- **Reduction to a stable Borel subgroup.** If every automorphism of a smooth connected
affine group over an algebraically closed field fixes a Borel subgroup
(`AutomorphismStableBorelStatement`), then every finite-order automorphism in characteristic
zero stabilizes a maximal torus: restrict the automorphism to a stable Borel subgroup `B`, where
it still has finite order, take a stable maximal torus of the solvable group `B`, and note that a
maximal torus of a Borel subgroup is a maximal torus of the ambient group. -/
theorem finiteOrderStableMaximalTorus_of_automorphismStableBorel
    (hA : AutomorphismStableBorelStatement.{u}) : FiniteOrderStableMaximalTorusStatement.{u} := by
  intro K _ _ _ H _ _ _ α m hm hαm
  obtain ⟨B, b, c, hb, hc⟩ := hA K H α
  have : Smooth B.X.hom := hb.smooth
  have : IsAffineHom B.X.hom := hb.isClosedSubgroup.isAffineHom
  have : ConnectedSpace B.X.left := hb.connectedSpace
  obtain ⟨cB, hcB, hcBm⟩ := exists_aut_of_comp_eq b hb.isClosedSubgroup α c hc hm hαm
  obtain ⟨T, j, β, hj, hβ⟩ :=
    solvableFiniteOrderStableMaximalTorus K B hb.isSolvableGroupScheme cB m hm hcBm
  obtain ⟨T', j', -, hj', f, hf⟩ := borelMaximalTorus K H B b hb
  have hconj : MaximalToriAreConjugate B :=
    solvableMaximalTorusConjugacy K B hb.isSolvableGroupScheme
  refine ⟨T, j ≫ b, β, ?_, ?_⟩
  · exact hconj.isMaximalTorus_comp b hb.isClosedSubgroup hj ⟨T', f, hf ▸ hj'⟩
  · rw [← Category.assoc, hβ, hcB, Category.assoc, hc, Category.assoc]

end Langlands.GroupScheme
