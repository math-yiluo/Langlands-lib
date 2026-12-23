import Langlands.Endoscopy.Weighted.OrbitPinningTransport

/-! # Comparing Lie splittings on common pinning generators -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LieSplitting

open StableOrbit LocalDuality TwistedConjugacy LieOrbitFactor

variable {Γ S S' Y Y' A A' : Type*} [Group Γ] [TopologicalSpace Γ]
  [Group S] [Group S'] [MulDistribMulAction Γ S] [MulDistribMulAction Γ S']
  [MulAction Γ Y] [MulAction S Y] [SMulDistribClass Γ S Y]
  [MulAction Γ Y'] [MulAction S' Y'] [SMulDistribClass Γ S' Y']
  {x : MulAction.fixedPoints Γ Y} {x' : MulAction.fixedPoints Γ Y'}
  [CommGroup A] [MulDistribMulAction Γ A] [CommGroup A'] [MulDistribMulAction Γ A']
  (p : LieSplitting S x A) (q : LieSplitting S' x' A')
  {χ : LocallyConstantH1 Γ A →* ℂˣ} {χ' : LocallyConstantH1 Γ A' →* ℂˣ}
  {L L' : ℂˣ} (τ : Transport (p.orbit χ L) (q.orbit χ' L'))

/-- Compare the two pinnings by a rational conjugation on generators. The
    coroot products and Springer representatives in pinned coordinates
    are simultaneous words in these generators. -/
structure CommonGenerators where
  u : S'
  fixed : ∀ σ : Γ, σ • u = u
  origin : q.g • x'.val = u • τ.point (p.g • x.val)
  letters : Set (S × S')
  letter : ∀ z ∈ letters, z.2 = MulAut.conj u (τ.group z.1)
  coroot : ∀ σ, (MulAut.conj p.g (p.r σ).val, MulAut.conj q.g (q.r σ).val) ∈
    Subgroup.closure letters
  springer : ∀ σ, (MulAut.conj p.g (p.n σ), MulAut.conj q.g (q.n σ)) ∈
    Subgroup.closure letters

namespace CommonGenerators
variable {ι : Type*}

private theorem word_mem (f : ι → S) (f' : ι → S') (w : List ι) :
    ((w.map f).prod, (w.map f').prod) ∈
      Subgroup.closure (Set.range fun i => (f i, f' i)) := by
  induction w with
  | nil => exact Subgroup.one_mem _
  | cons i w hw =>
    have hi : (f i, f' i) ∈ Subgroup.closure (Set.range fun i => (f i, f' i)) :=
      Subgroup.subset_closure (Set.mem_range_self i)
    exact Subgroup.mul_mem _ hi hw

/-- Common coroot and Springer words in indexed generators of the pinned
    groups give simultaneous membership in the generated subgroup. -/
def ofWords (u : S') (fixed : ∀ σ : Γ, σ • u = u)
    (origin : q.g • x'.val = u • τ.point (p.g • x.val))
    (f : ι → S) (f' : ι → S') (matchLetter : ∀ i, f' i = MulAut.conj u (τ.group (f i)))
    (v w : Γ → List ι)
    (pv : ∀ σ, MulAut.conj p.g (p.r σ).val = ((v σ).map f).prod)
    (qv : ∀ σ, MulAut.conj q.g (q.r σ).val = ((v σ).map f').prod)
    (pw : ∀ σ, MulAut.conj p.g (p.n σ) = ((w σ).map f).prod)
    (qw : ∀ σ, MulAut.conj q.g (q.n σ) = ((w σ).map f').prod) :
    CommonGenerators p q τ where
  u := u
  fixed := fixed
  origin := origin
  letters := Set.range fun i => (f i, f' i)
  letter := by rintro _ ⟨i, rfl⟩; exact matchLetter i
  coroot σ := by rw [pv, qv]; exact word_mem f f' (v σ)
  springer σ := by rw [pw, qw]; exact word_mem f f' (w σ)

variable {p q τ} (C : CommonGenerators p q τ)

/-- The quotient of the two transporters lies in the actual stabilizer. -/
def offset : isotropy S' x' :=
  ⟨(C.u * τ.group p.g)⁻¹ * q.g, by
    change ((C.u * τ.group p.g)⁻¹ * q.g) • x'.val = x'.val
    rw [mul_smul, C.origin, τ.point_smul, ← mul_smul C.u, inv_smul_smul]⟩

theorem pin : q.g = C.u * τ.group p.g * C.offset.val := by
  change _ = _ * ((_ * _)⁻¹ * q.g)
  rw [mul_inv_cancel_left]

theorem word (z : S × S') (hz : z ∈ Subgroup.closure C.letters) :
    z.2 = MulAut.conj C.u (τ.group z.1) := by
  induction hz using Subgroup.closure_induction with
  | mem z hz => exact C.letter z hz
  | one => simp
  | mul z w _ _ hz hw => simp only [Prod.fst_mul, Prod.snd_mul, map_mul, hz, hw]
  | inv z _ hz => simp only [Prod.fst_inv, Prod.snd_inv, map_inv, hz]

theorem unpin (a : S) (b : S')
    (h : (MulAut.conj p.g a, MulAut.conj q.g b) ∈ Subgroup.closure C.letters) :
    b = C.offset.val⁻¹ * τ.group a * C.offset.val := by
  have hc := C.word _ h
  change q.g * b * q.g⁻¹ = C.u * τ.group (p.g * a * p.g⁻¹) * C.u⁻¹ at hc
  calc
    b = q.g⁻¹ * (q.g * b * q.g⁻¹) * q.g := by group
    _ = _ := by rw [hc, C.pin, map_mul, map_mul, map_inv]; group

include C in
theorem coroot_eq (σ : Γ) : q.r σ = τ.stabilizer (p.r σ) := by
  have he : τ.stabilizer (p.r σ) * C.offset = C.offset * τ.stabilizer (p.r σ) :=
    q.e.injective (by rw [map_mul, map_mul, mul_comm])
  have hc : τ.group (p.r σ).val * C.offset.val = C.offset.val * τ.group (p.r σ).val :=
    congrArg Subtype.val he
  apply Subtype.ext
  change (q.r σ).val = τ.group (p.r σ).val
  rw [C.unpin _ _ (C.coroot σ), mul_assoc, hc, inv_mul_cancel_left]

/-- Transport of the original pinning, without choosing a lift of the
    stabilizer offset independently. -/
def change : PinningChange p q τ where
  u := C.u
  fixed := C.fixed
  b := C.offset
  pin := C.pin
  coroot := C.coroot_eq
  springer σ := C.unpin _ _ (C.springer σ)

include C in
theorem base_eq (hχ : τ.PullsCharacter) (hL : L' = L) :
    (q.orbit χ' L').base = (p.orbit χ L).base :=
  C.change.base_eq hχ hL

include C in
theorem factor_eq (hχ : τ.PullsCharacter) (hL : L' = L) (g : Transporter S x) :
    (q.orbit χ' L').factor (τ.point (g.val • x.val)) = (p.orbit χ L).factor (g.val • x.val) :=
  C.change.factor_eq hχ hL g

end CommonGenerators
end Langlands.Endoscopy.Weighted.LieSplitting
