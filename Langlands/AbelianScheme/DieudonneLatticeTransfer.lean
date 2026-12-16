import Langlands.Geometry.FormalGroup.DieudonneIntegralModel
import Langlands.AbelianScheme.PDivisibleIsogenyRealizationStatement

/-! # Transfer of a Dieudonné lattice through tower isogenies -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 120000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open CategoryTheory AlgebraicGeometry
open scoped TensorProduct
universe u
namespace Langlands.AbelianScheme
open DieudonneModule
variable {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "L" => FractionRing (WittVector p k)
local notation "Tower" => PDivisibleGroup (CommRingCat.of k) p
local notation "Ab" => AbelianScheme (Spec (CommRingCat.of k))

/-- A pair of tower morphisms inducing a prescribed integral structure on
rational Dieudonné modules after dividing the forward pullback by `p ^ a`. -/
structure LatticeIsogeny (D : DieudonneRealization p k) (G : Tower)
    (N : Submodule W (D.obj G).RationalSpace) where
  H : Tower
  a : ℕ
  b : ℕ
  f : G ⟶ H
  g : H ⟶ G
  fg : f ≫ g = p ^ (a + b) • 𝟙 G
  gf : g ≫ f = p ^ (a + b) • 𝟙 H
  model : IntegralModel (D.obj G) (D.obj H)
  image : Set.range model.embed = (N : Set _)
  scaled : ∀ x, (1 : L) ⊗ₜ[W] (D.mapHom G H f).val x = (p ^ a : ℕ) • model.embed x

namespace LatticeIsogeny
variable (D : DieudonneRealization p k) {G H : PDivisibleGroup (CommRingCat.of k) p}

private theorem composite {M : DieudonneModule p k} (i : IntegralModel M (D.obj G))
    (j : IntegralModel M (D.obj H)) (f : G ⟶ H) (g : H ⟶ G) (a b : ℕ)
    (hf : ∀ x, i.embed ((D.mapHom G H f).val x) = (p ^ a : ℕ) • j.embed x)
    (hg : ∀ x, j.embed ((D.mapHom H G g).val x) = (p ^ b : ℕ) • i.embed x) :
    f ≫ g = p ^ (a + b) • 𝟙 G := by
  apply (D.mapHom G G).injective
  apply Subtype.ext
  rw [D.map_comp, map_nsmul (D.mapHom G G) (p ^ (a + b)) (𝟙 G)]
  change _ = (p ^ (a + b) : ℕ) • (D.mapHom G G (𝟙 G)).val
  rw [D.map_id]
  apply LinearMap.ext
  intro x
  apply i.inj
  rw [LinearMap.comp_apply, hf, hg, LinearMap.smul_apply, LinearMap.id_apply,
    map_nsmul, pow_add, mul_smul]

/-- Realize a stable lattice by two inverse tower maps up to a power of `p`. -/
theorem exists_of_stable (G : Tower) (N : Submodule W (D.obj G).RationalSpace)
    [Submodule.IsLattice L N]
    (hF : ∀ x ∈ N, (D.obj G).rationalFrobenius x ∈ N)
    (hV : ∀ x ∈ N, (D.obj G).rationalVerschiebung x ∈ N) :
    Nonempty (LatticeIsogeny D G N) := by
  let i := IntegralModel.standard (D.obj G)
  obtain ⟨H, e, he⟩ := D.essentiallySurjective (IntegralModel.ofLattice (D.obj G) N hF hV)
  let j := (IntegralModel.lattice (D.obj G) N hF hV).reindex e he
  obtain ⟨a, u, hu⟩ := j.compare i
  obtain ⟨b, v, hv⟩ := i.compare j
  obtain ⟨f, rfl⟩ := (D.mapHom G H).surjective u
  obtain ⟨g, rfl⟩ := (D.mapHom H G).surjective v
  refine ⟨⟨H, a, b, f, g, composite D i j f g a b hu hv, ?_, j, ?_, hu⟩⟩
  · rw [add_comm]
    exact composite D j i g f b a hv hu
  · change Set.range (N.subtype ∘ e) = _
    rw [Function.Surjective.range_comp e.surjective]
    change (LinearMap.range N.subtype : Set (D.obj G).RationalSpace) = _
    rw [Submodule.range_subtype]

private theorem scale_comp {A B : Ab} (q : A ⟶ B) (s : B ⟶ A) (m n : ℕ)
    (hm : m ≠ 0) (hn : n ≠ 0) (h : q ≫ s = (m * n) • 𝟙 A) :
    comp0 A B A ((m : ℚ)⁻¹ • homToHom0 q) ((n : ℚ)⁻¹ • homToHom0 s) = id0 A := by
  have hm' : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast hn
  rw [map_smul (comp0 A B A), LinearMap.smul_apply, map_smul, comp0_homToHom0, h, map_nsmul,
    homToHom0_id, ← Nat.cast_smul_eq_nsmul ℚ, Nat.cast_mul, mul_smul,
    smul_comm (n : ℚ)⁻¹ (m : ℚ), inv_smul_smul₀ hn', inv_smul_smul₀ hm']

omit [CharP k p] [PerfectRing k p] in
private theorem scaled_iso {A B : Ab} (q : A ⟶ B) (s : B ⟶ A) (a b : ℕ)
    (hqs : q ≫ s = p ^ (a + b) • 𝟙 A) (hsq : s ≫ q = p ^ (a + b) • 𝟙 B) :
    ∃ e : Rationalization.of B ≅ Rationalization.of A,
      (p ^ a : ℕ) • e.inv = homToHom0 q := by
  have ha := pow_ne_zero a (Fact.out : p.Prime).ne_zero
  have hb := pow_ne_zero b (Fact.out : p.Prime).ne_zero
  rw [pow_add] at hqs hsq
  rw [mul_comm] at hsq
  refine ⟨⟨((↑(p ^ b : ℕ) : ℚ)⁻¹ • homToHom0 s : Hom0 B A),
    ((↑(p ^ a : ℕ) : ℚ)⁻¹ • homToHom0 q : Hom0 A B),
    scale_comp s q _ _ hb ha hsq, scale_comp q s _ _ ha hb hqs⟩, ?_⟩
  change (p ^ a : ℕ) • ((↑(p ^ a : ℕ) : ℚ)⁻¹ • homToHom0 q : Hom0 A B) = homToHom0 q
  rw [← Nat.cast_smul_eq_nsmul ℚ, smul_inv_smul₀ (by exact_mod_cast ha : (↑(p ^ a : ℕ) : ℚ) ≠ 0)]

/-- Contravariant pullback through a tower isomorphism is surjective over the Witt ring. -/
theorem surjective_of_iso {H J : Tower} (e : H ≅ J) :
    Function.Surjective (D.mapHom H J e.hom).val := by
  intro x
  refine ⟨(D.mapHom J H e.inv).val x, ?_⟩
  rw [← LinearMap.comp_apply, ← D.map_comp, e.hom_inv_id, D.map_id, LinearMap.id_apply]

private theorem pullback_scaled {A B : Ab} (q : A ⟶ B)
    (e : Rationalization.of B ≅ Rationalization.of A) (a : ℕ)
    (he : (p ^ a : ℕ) • e.inv = homToHom0 q) (x : (D.obj (B.pDivisibleGroup p)).X) :
    (p ^ a : ℕ) • D.rationalMap (G := A.pDivisibleGroup p) (H := B.pDivisibleGroup p)
      ((rationalPDivisibleGroupFunctor (CommRingCat.of k) p).map e.inv) (1 ⊗ₜ[W] x) =
        (1 : L) ⊗ₜ[W] (D.mapHom (A.pDivisibleGroup p) (B.pDivisibleGroup p)
          ((pDivisibleGroupFunctor (CommRingCat.of k) p).map q)).val x := by
  let R := rationalPDivisibleGroupFunctor (CommRingCat.of k) p
  let : R.Additive := by unfold R rationalPDivisibleGroupFunctor; infer_instance
  have h := congrArg (fun f => R.map f) he
  rw [Functor.map_nsmul] at h
  have hr : (p ^ a : ℕ) • R.map e.inv =
      PDivisibleGroup.RationalHom.ofHom ((pDivisibleGroupFunctor (CommRingCat.of k) p).map q) :=
    h.trans (rationalPDivisibleGroupFunctor_map_homToHom0 p q)
  have hD := congrArg (D.rationalMap (G := A.pDivisibleGroup p) (H := B.pDivisibleGroup p)) hr
  rw [map_nsmul] at hD
  have hf := D.rationalMap_ofHom (G := A.pDivisibleGroup p) (H := B.pDivisibleGroup p)
    ((pDivisibleGroupFunctor (CommRingCat.of k) p).map q)
  exact DFunLike.congr_fun (hD.trans hf) (1 ⊗ₜ[W] x)

variable {D}

/-- Given abelian realization of tower isogenies, the normalized inverse
marking induces the chosen integral model on every integral vector. -/
theorem realize (hT : PDivisibleIsogenyRealizationStatement.{u}) {A : Ab}
    {N : Submodule W (D.obj (A.pDivisibleGroup p)).RationalSpace}
    (t : LatticeIsogeny D (A.pDivisibleGroup p) N) :
    ∃ (B : Ab) (e : Rationalization.of B ≅ Rationalization.of A) (τ : t.H ≅ B.pDivisibleGroup p),
      ∀ x : (D.obj (B.pDivisibleGroup p)).X,
        D.rationalMap (G := A.pDivisibleGroup p) (H := B.pDivisibleGroup p)
          ((rationalPDivisibleGroupFunctor (CommRingCat.of k) p).map e.inv) (1 ⊗ₜ[W] x) =
            t.model.embed ((D.mapHom t.H (B.pDivisibleGroup p) τ.hom).val x) := by
  obtain ⟨B, q, s, τ, _, hqs, hsq, hf, _⟩ :=
    hT p k A t.H t.f t.g (t.a + t.b) t.fg t.gf
  obtain ⟨e, he⟩ := scaled_iso q s t.a t.b hqs hsq
  refine ⟨B, e, τ, fun x => ?_⟩
  let : CharZero L := charZero_of_injective_ringHom (padicToWittFraction p k).injective
  have hp : (↑(p ^ t.a : ℕ) : L) ≠ 0 := by
    exact_mod_cast pow_ne_zero t.a (Fact.out : p.Prime).ne_zero
  apply smul_right_injective (D.obj (A.pDivisibleGroup p)).RationalSpace hp
  dsimp only
  rw [Nat.cast_smul_eq_nsmul, Nat.cast_smul_eq_nsmul, pullback_scaled D q e t.a he,
    ← hf, D.map_comp, LinearMap.comp_apply, t.scaled]

end LatticeIsogeny
end Langlands.AbelianScheme
