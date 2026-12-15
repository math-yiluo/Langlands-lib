import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittQuadratic
/-! # Embeddings in the rational Witt field from labeled roots -/
noncomputable section
open NumberField IsLocalRing
open scoped NumberField
set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount
open KottwitzDual KottwitzLocal KottwitzUnramified CrystalPeriod

variable {p : ℕ} [Fact p.Prime] {k : Type} [Field k] [CharP k p] [PerfectRing k p]
local notation "W" => WittVector p k
local notation "F" => FractionRing W
local notation "B" => AlgebraicClosure F
local notation "ι" => algebraMap W F
local notation "ι'" => algebraMap F B
variable {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    (C : WittClosure p k) (θ : ℂ →+* PadicAlgCl p) (τ : L →+* ℂ)
local notation "τ'" => ComplexEmbedding.conjugate τ
namespace WittQuadratic
variable {C θ τ} (Q : WittQuadratic C θ τ)
local notation "σ" => WittVector.FractionRing.frobenius p k
local notation "cL" => (IsCMField.complexConj L).toRingEquiv.toRingHom

private local instance : CharZero F := charZero_of_injective_ringHom
  (DieudonneModule.padicToWittFraction p k).injective

section
omit [PerfectRing k p] [IsCMField L]
private theorem generates (S : Subalgebra ℚ L) (h : (Q.x : L) ∈ S) : S = ⊤ := by
  let : IsSimpleOrder (Subalgebra ℚ L) := Subalgebra.isSimpleOrder_of_finrank
    (Algebra.IsQuadraticExtension.finrank_eq_two ℚ L)
  refine (eq_bot_or_eq_top S).resolve_left fun e => ?_
  rw [e] at h
  obtain ⟨q, hq⟩ := Algebra.mem_bot.mp h
  have he : τ Q.x = τ' Q.x := by rw [← hq]; simp
  apply Q.unit.ne_zero
  apply (IsFractionRing.injective W F)
  apply (ι').injective
  rw [map_zero, map_zero, map_sub, map_sub, ← Q.first, ← Q.second, he, sub_self]

private theorem eq_of_generator (f g : L →+* F) (h : f Q.x = g Q.x) : f = g := by
  have htop := Q.generates (AlgHom.equalizer f.toRatAlgHom g.toRatAlgHom) h
  ext x
  change x ∈ AlgHom.equalizer f.toRatAlgHom g.toRatAlgHom
  rw [htop]; trivial

include Q in
private theorem exists_embedding : ∃ α : L →+* F, ∀ x, ι' (α x) = C.map (θ (τ x)) := by
  let j := (ι').toRatAlgHom
  let f := (C.map.comp (θ.comp τ)).toRatAlgHom
  have ht := Q.generates (j.range.comap f) ⟨ι Q.a, Q.first.symm⟩
  let g := f.codRestrict j.range fun x => by
    change x ∈ j.range.comap f
    rw [ht]; trivial
  let e := AlgEquiv.ofInjective j j.injective
  refine ⟨(e.symm.toAlgHom.comp g).toRingHom, fun x => ?_⟩
  exact congrArg Subtype.val (e.apply_symm_apply (g x))

/-- The embedding selected by the first root. -/
def embedding : L →+* F := Q.exists_embedding.choose

end
/-- The embedding selected by the conjugate root. -/
def other : L →+* F := Q.embedding.comp (cL)

omit [PerfectRing k p] [IsCMField L] in
theorem embedding_spec (x : L) : ι' (Q.embedding x) = C.map (θ (τ x)) :=
  Q.exists_embedding.choose_spec x

omit [PerfectRing k p] [IsCMField L] in
theorem embedding_x : Q.embedding Q.x = ι Q.a :=
  (ι').injective ((Q.embedding_spec _).trans Q.first)

omit [PerfectRing k p] in
theorem other_x : Q.other Q.x = ι Q.b := by
  apply (ι').injective
  change ι' (Q.embedding (IsCMField.complexConj L Q.x)) = _
  rw [embedding_spec, IsCMField.complexEmbedding_complexConj L τ]
  exact Q.second

omit [IsCMField L] in
theorem frobenius_embedding (h : frobeniusPerm L p θ τ = τ) :
    (σ).toRingHom.comp Q.embedding = Q.embedding := by
  apply Q.eq_of_generator
  rw [RingHom.comp_apply, embedding_x]
  change (σ) (ι Q.a) = _
  rw [WittVector.FractionRing.frobenius,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    (Q.frobenius_fixed h).1]

theorem frobenius_other (h : frobeniusPerm L p θ τ ≠ τ) :
    (σ).toRingHom.comp Q.other = Q.embedding := by
  apply Q.eq_of_generator
  rw [RingHom.comp_apply, other_x, embedding_x]
  change (σ) (ι Q.b) = _
  rw [WittVector.FractionRing.frobenius,
    IsFractionRing.ringEquivOfRingEquiv_algebraMap,
    (Q.frobenius_swaps h).2]

end WittQuadratic
end Langlands.Shimura.PEL.KottwitzPointCount
