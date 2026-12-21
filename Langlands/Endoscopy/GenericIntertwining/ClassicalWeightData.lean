import Langlands.Endoscopy.GenericIntertwining.ArthurNormalizingFactor
import Langlands.Endoscopy.GenericIntertwining.ClassicalWeightPath
import Langlands.Endoscopy.GenericIntertwining.UnramifiedTwist
import Langlands.Endoscopy.Classical.TitsProduct
import Langlands.Endoscopy.Classical.TitsRootActionProof

/-! # Classical weight data for Arthur's normalizing factors

For a classical group read through a Tits frame `A : Frame k n K G` (matrix coordinates over a
splitting field `K`, in which the diagonal torus has cocharacter lattice `Lattice n`) and the
combinatorial Levi datum `M̂ : Levi k n` of a Levi subgroup `M`, this module reads off the
weight data of Arthur's normalizing factors (2.3.3). The dual weights `β` are the restrictions
`restrict M̂ r` of the absolute coroots `r` of `G` (the roots of the dual group) to the split
central cocharacters of `M̂`. Arthur's representation `ρ_{Q'|Q}` of `ᴸM` on
`n̂_{Q'} / (n̂_{Q'} ∩ n̂_Q)` is the sum of the full `β`-weight spaces of the dual Lie algebra over
the weights `β` of `n̂_{Q'}` that are not weights of `n̂_Q`. Its contragredient `ρ^∨_{Q'|Q}`,
which enters (2.3.3), is the sum of the `β`-weight spaces over the weights `β` of `n̂_Q` that
are not weights of `n̂_{Q'}`. The twist `φ_λ` acts on the `β`-weight space through
`|·|^{⟨λ, β⟩}`.
-/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight
open _root_.Langlands.LocalFactor _root_.Langlands.LocalFactor.CommonClosure
open _root_.Langlands.LocalFactor.CommonClosureWeilDeligne
open scoped Classical

universe u v g t r w

namespace ArthurNormalization

/-- All absolute coroots of kind `k` and rank `n`: the positive coroots and their negatives. -/
def coroots (k : Kind) (n : ℕ) : Finset (Lattice n) :=
  positive k n ∪ (positive k n).image Neg.neg

variable {k : Kind} {n : ℕ} {K : Type r} [Field K] {G : Type g} [Group G]

/-- The cocharacter `x` is central in `L`: in the coordinates of the frame `A`, its torus
values commute with every element of `L`. -/
def CentralIn (A : Frame k n K G) (L : Subgroup G) (x : Lattice n) : Prop :=
  ∀ g ∈ L, ∀ s : Kˣ, A.read g * torus k K x s = torus k K x s * A.read g

/-- The cocharacter `y` is nonnegative on `H`: in the coordinates of the frame `A`, every
nonzero entry `(i, j)` of an element of `H` has torus weight
`exponent k y i - exponent k y j ≥ 0`. -/
def NonnegativeOn (A : Frame k n K G) (H : Subgroup G) (y : Lattice n) : Prop :=
  ∀ g ∈ H, ∀ i j, A.read g i j ≠ 0 → exponent k y j ≤ exponent k y i

/-- The coroot `r` is positive on `H` relative to `M̂`: some split central cocharacter `y` of
`M̂` that is nonnegative on `H` pairs positively with `r`. -/
def PositiveOn (A : Frame k n K G) (Mhat : Levi k n) (H : Subgroup G) (r : Lattice n) : Prop :=
  ∃ y ∈ Mhat.splitCenter, NonnegativeOn A H y ∧ 0 < dotProduct r y

/-- The dual weights of `n̂_P`: the restrictions to the split centre of `M̂` of the coroots
positive on `P`. -/
def nilradicalWeights (A : Frame k n K G) (Mhat : Levi k n) (P : Subgroup G) :
    Finset (Weight n) :=
  ((coroots k n).filter (PositiveOn A Mhat P)).image (restrict Mhat)

/-- The dual weights of `n̂_H ∩ 𝔩̂`, for a root Levi subgroup `L` and a parabolic subgroup `H`
of `L` with Levi factor `M`: the restrictions of the coroots positive on `H` that are
orthogonal to every split central cocharacter of `M̂` central in `L`. -/
def leviWeights (A : Frame k n K G) (Mhat : Levi k n) (L H : Subgroup G) : Finset (Weight n) :=
  ((coroots k n).filter fun r => PositiveOn A Mhat H r ∧
    ∀ x ∈ Mhat.splitCenter, CentralIn A L x → dotProduct r x = 0).image (restrict Mhat)

/-- The exponent `⟨λ_s, β⟩ = ∑_i s_i β(wt_i)` of the dual weight `β` at the twist parameter
`s`, for block characters `wt : ι → Lattice n`. -/
def blockExponent {ι : Type t} [Fintype ι] (wt : ι → Lattice n) (β : Weight n) (s : ι → ℂ) :
    ℂ :=
  ∑ i, s i * ((β (wt i) : ℤ) : ℂ)

/-- The block characters `wt` represent the unramified twists of `H`. Each `wt i` is a split
central cocharacter of `M̂`, and every split central cocharacter `x` of `M̂` has a value
`m ∈ M` at `ϖ`, read by the frame as `torus k K x ϖ`, at which the twisting character is
`q^{-∑_i s_i H(m)_i} = qF^{-∑_i s_i ⟨wt_i, x⟩}` for every `s`. -/
def ExponentsMatch {ι : Type t} [Fintype ι] (A : Frame k n K G) (Mhat : Levi k n)
    {M : Subgroup G} (H : M →* Multiplicative (ι → ℤ)) (q qF : ℝ) (ϖ : Kˣ)
    (wt : ι → Lattice n) : Prop :=
  (∀ i, wt i ∈ Mhat.splitCenter) ∧
    ∀ x ∈ Mhat.splitCenter, ∃ m : M, A.read (m : G) = torus k K x ϖ ∧
      ∀ s : ι → ℂ, (unramifiedCharacter H q s m : ℂ) =
        Complex.exp (-(∑ i, s i * ((dotProduct (wt i) x : ℤ) : ℂ)) * (Real.log qF : ℂ))

/-- The weight data of a classical group read through the frame `A`, at the Levi datum `M̂`:
the weights are `leviWeights A M̂`, the pairs are the weight-space pairs `pair β` of the
parameter, and the exponents are `blockExponent wt`. -/
def frameWeightData {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {ι : Type t} [Fintype ι] (A : Frame k n K G) (Mhat : Levi k n) (wt : ι → Lattice n)
    (pair : Weight n → Pair.{u,v} F E)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous) :
    WeightData.{u,v} F E G (Weight n) ι where
  weights := leviWeights A Mhat
  pair := pair
  cont := cont
  exponent := blockExponent wt

/-- The weights of `ρ^∨_{Q'|Q}` split along the separating root Levi subgroups. For `Q, Q'`
in `P(M)` and every `f`, the product of `f` over the weights `leviWeights A M̂ L (Q.P ∩ L)`,
taken over the root Levi subgroups `L` separating `Q` and `Q'`, is the product of `f` over
the weights of `n̂_Q` that are not weights of `n̂_{Q'}`. -/
def WeightPartition {κ : Type w} [TopologicalSpace G] (std : κ → Parabolic G) (M : Subgroup G)
    (A : Frame k n K G) (Mhat : Levi k n) : Prop :=
  ∀ (f : Weight n → ℂ), ∀ Q ∈ parabolicsWithLevi std M, ∀ Q' ∈ parabolicsWithLevi std M,
    (∏ᶠ L ∈ separatingLevis std M Q Q', ∏ β ∈ leviWeights A Mhat L (Q.P ⊓ L), f β) =
      ∏ β ∈ nilradicalWeights A Mhat Q.P \ nilradicalWeights A Mhat Q'.P, f β

/-- Arthur's formula (2.3.3) for the frame weight data: under `WeightPartition`, the normalizing
factor `r_{Q'|Q}(φ_λ)` is the product of the rank-one factors over the weights of
`ρ^∨_{Q'|Q}`: the weights of `n̂_Q` that are not weights of `n̂_{Q'}`. -/
theorem normalizingFactor_frameWeightData {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {E : Extension F} {κ : Type w} [TopologicalSpace G] {std : κ → Parabolic G}
    {M : Subgroup G} {A : Frame k n K G} {Mhat : Levi k n}
    (h : WeightPartition std M A Mhat) (C : Conventions.{u,v} F E) {ι : Type t} [Fintype ι]
    (wt : ι → Lattice n) (pair : Weight n → Pair.{u,v} F E)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous) (lam : ι → ℂ)
    {Q Q' : LeviParabolic M} (hQ : Q ∈ parabolicsWithLevi std M)
    (hQ' : Q' ∈ parabolicsWithLevi std M) :
    normalizingFactor std M C (frameWeightData A Mhat wt pair cont) lam Q Q' =
      ∏ β ∈ nilradicalWeights A Mhat Q.P \ nilradicalWeights A Mhat Q'.P,
        rankOneFactor C (pair β) (cont β) (blockExponent wt β lam) :=
  h (fun β => rankOneFactor C (pair β) (cont β) (blockExponent wt β lam)) Q hQ Q' hQ'

/-- The transport of dual weights by a signed permutation `a`: `β ↦ β ∘ a⁻¹`. -/
def weightTransport (a : Signed n) : Weight n ≃ Weight n where
  toFun β y := β (a.inverse.act y)
  invFun β y := β (a.act y)
  left_inv β := funext fun y => by simp only [Signed.inverse_act_act]
  right_inv β := funext fun y => by simp only [Signed.act_inverse_act]

omit [Field K] [Group G] in
/-- If `a` carries the split central cocharacters of `M̂` onto those of `M̂'`, the transport of
the restriction of `r` to `M̂` is the restriction of `a r` to `M̂'`. -/
theorem weightTransport_restrict (a : Signed n) {Mhat Mhat' : Levi k n}
    (h : ∀ y, a.act y ∈ Mhat'.splitCenter ↔ y ∈ Mhat.splitCenter) (r : Lattice n) :
    weightTransport a (restrict Mhat r) = restrict Mhat' (a.act r) := by
  funext y
  have hy := h (a.inverse.act y)
  rw [Signed.act_inverse_act] at hy
  have hd := Signed.dotProduct_act a r (a.inverse.act y)
  rw [Signed.act_inverse_act] at hd
  change (if a.inverse.act y ∈ Mhat.splitCenter then dotProduct r (a.inverse.act y) else 0) =
    (if y ∈ Mhat'.splitCenter then dotProduct (a.act r) y else 0)
  rw [hd]
  exact if_congr hy.symm rfl rfl

omit [Field K] [Group G] in
/-- The block exponents of the transported weights at the transported block characters agree
with the original ones. -/
theorem blockExponent_weightTransport {ι : Type t} [Fintype ι] (a : Signed n)
    (wt : ι → Lattice n) (β : Weight n) (s : ι → ℂ) :
    blockExponent (fun i => a.act (wt i)) (weightTransport a β) s = blockExponent wt β s := by
  simp only [blockExponent, weightTransport, Equiv.coe_fn_mk, Signed.inverse_act_act]

end ArthurNormalization

end Langlands.Endoscopy.GenericIntertwining
