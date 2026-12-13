import Langlands.BaseChange.Unitary.SimilitudeTwistedGramWitness

/-! # The prescribed value of the cyclic product -/

noncomputable section

open Langlands.CentralSimple Langlands.Shimura Langlands.GroupScheme.TensorGaloisPoint
open Langlands.Algebra (tensorNormUnits)
open Langlands.TraceFormula
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k K P B R L : Type} [Field k] [Field K] [Field P]
  [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  [Ring B] [Algebra k B] [CommRing R] [Algebra k R] [Field L] [Algebra k L]
  {s : AlgebraInvolution k B} {g : s.similitudes}
  (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g)

/-- The diagonal point written using the centralizer and multiplier. -/
def IsGramDiagonal (x : Ambient k K P R) : Prop :=
  gramCentralizerMap e x.1 = extendUnit R (s.underlyingUnit g) ∧
  x.2 = (s.baseChange R).multiplier (s.diagonalPoints R g)

theorem exists_gramDiagonal : ∃ x : Ambient k K P R, IsGramDiagonal e x := by
  obtain ⟨p, hp⟩ := exists_gramCentralizerMap_of_commute (K := K) (R := R) e _ (Commute.refl _)
  exact ⟨(p, _), hp, rfl⟩

variable {e} {x : Ambient k K P R}

theorem IsGramDiagonal.map {S : Type} [CommRing S] [Algebra k S]
    (hx : IsGramDiagonal e x) (f : R →ₐ[k] S) : IsGramDiagonal e (ambientMap f x) := by
  constructor
  · refine (gramCentralizerMap_naturality e f x.1).trans ?_
    rw [hx.1]
    apply Units.ext
    change f 1 ⊗ₜ[k] (s.underlyingUnit g).val = (1 : S) ⊗ₜ[k] (s.underlyingUnit g).val
    rw [map_one]
  · change Units.map f.toMonoidHom x.2 = _
    rw [hx.2]
    apply Units.ext
    exact f.commutes (s.multiplier g).val

set_option maxHeartbeats 600000 in
theorem IsGramDiagonal.resolution_eq [Algebra.IsQuadraticExtension K P]
    [Algebra.IsSeparable K P] [FiniteDimensional K P]
    (hx : IsGramDiagonal e x)
    (hn : ∀ p : P, s (e p).val * (e p).val = (e (algebraMap K P (Algebra.norm K p))).val) :
    resolution k K P R x = 1 := by
  rw [resolution_apply, div_eq_iff_eq_mul, one_mul]
  apply gramFixedUnits_injective e
  have H := gramCentralizerUnits_gram e hn x.1
  rw [gramCentralizerUnits_val] at H
  rw [← H, gramFixedUnits_scalar, hx.2]
  change (s.baseChange R).leftGram (gramCentralizerMap e x.1) = _
  rw [hx.1]
  exact ((s.baseChange R).mem_similitudes_iff_units _).mp (s.diagonalPoints R g).property

local notation "F" => L ⊗[k] R
variable {σ : L ≃ₐ[k] L} {l : ℕ}
variable {y : (s.baseChange (L ⊗[k] R)).similitudes}
local notation "τ" => coefficientConjugate k L R σ
local notation "Tw" => coefficientUnits (B := B) τ
local notation "emb" => gramCentralizerMap (K := K) (R := F) e

private theorem norm_value {G : Type} [Group G] {T : G →* G} {W u b a : G}
    (hp : W * u = b * T W) (hn : W * similitudeOrderedNorm T l u = a * W)
    (hw : T^[l] W = W) : similitudeOrderedNorm T l b = a := by
  have he := similitudeOrderedNorm_intertwine l hp
  rw [hw, hn, mul_left_inj] at he
  exact he.symm

private theorem prod_norm {U V G : Type} [CommGroup U] [CommGroup V] [Group G]
    {T : U →* U} {S : V →* V} {H : G →* G} (f : U →* G) (hf : Function.Injective f)
    (he : ∀ p, f (T p) = H (f p)) (b c : U × V)
    (h₁ : similitudeOrderedNorm H l (f b.1) = f c.1)
    (h₂ : similitudeOrderedNorm S l b.2 = c.2) :
    cyclicOrbitProduct (T.prodMap S) l b = c := by
  rw [← similitudeOrderedNorm_commutative]
  apply Prod.ext
  · apply hf
    exact (similitudeOrderedNorm_map (f.comp (MonoidHom.fst U V))
      (T := T.prodMap S) (S := H) (fun p => he p.1) l b).trans h₁
  · exact (similitudeOrderedNorm_map (MonoidHom.snd U V)
      (T := T.prodMap S) (S := S) (fun _ => rfl) l b).trans h₂

set_option maxHeartbeats 600000 in
theorem TwistedGramWitness.isAmbientCyclicNorm (w : TwistedGramWitness (R := R) (K := K) e σ l y)
    (h : IsCyclicAlgebra σ l) (hx : IsGramDiagonal e x) : IsAmbientCyclicNorm σ l x w.ambient := by
  have hg := hx.map (cyclicInclusion k L R)
  have he := norm_value (T := Tw) (l := l) (W := w.conjugator) (b := emb w.central)
    w.point_eq w.norm_eq (coefficientUnits_iterate h w.conjugator)
  exact prod_norm (T := Units.map (centralizerMap K P τ).toMonoidHom)
    (S := Units.map (τ).toMonoidHom) (H := Tw) (l := l) (emb)
    (gramCentralizerMap_injective (K := K) (R := F) e)
    (gramCentralizerMap_naturality e τ) w.ambient (ambientMap (cyclicInclusion k L R) x)
    (he.trans hg.1.symm) (w.multiplier_eq.trans hg.2.symm)

end Langlands.BaseChange.Unitary.SimilitudeTorus
