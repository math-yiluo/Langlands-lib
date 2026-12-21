import Langlands.Endoscopy.CoTempered.MixedOperators
import Langlands.Endoscopy.Parameter.TemperedProduct
import Langlands.Representation.NormalizedIntertwining.SegmentInducedMaps
import Langlands.Representation.Classification.SegmentHeadJacquetStatement

/-! # The induction side of the mixed comparison on the actual induced representations -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Parameter Parameter.LocalKind Packet Langlands.Weil.Local
open Langlands.LocalFactor CommonClosure CommonClosureWeilDeligne Filter _root_.Topology
open Langlands.Endoscopy.LocalFactor NonabelianSystem.DeligneHenniart

universe u t l g₀ u₀ v₀ w₀

namespace MixedOperators.Normalized

variable {G : Type g₀} [Group G] {U : Type u₀} [AddCommGroup U] [Module ℂ U]
  {V : Type v₀} [AddCommGroup V] [Module ℂ V] {W : Type w₀} [AddCommGroup W] [Module ℂ W]
  {δ : Representation ℂ G U} {I : Representation ℂ G V} {π : Representation ℂ G W}

/-- Rescaling the diagonal family by a scalar function `v` that is analytic at `0` with
`v 0 = 1` turns families related by the factors `a` and `b * v` into the induction side
for `a` and `b`. -/
def ofScaled {E : MixedTransition.Extension δ I π} {θ : G ≃* G} {a b : ℂ → ℂ}
    {S : U ≃ₗ[ℂ] U} {A : W ≃ₗ[ℂ] W}
    (middle : ℂ → Module.End ℂ V) (diagonal : ℂ → Module.End ℂ U) (v : ℂ → ℂ)
    (reg : MixedTransition.Regular middle) (regSub : MixedTransition.Regular diagonal)
    (hv : AnalyticAt ℂ v 0) (hv0 : v 0 = 1)
    (normalized : ∀ g x, middle 0 (I g x) = I (θ g) (middle 0 x))
    (onQuot : ∀ x, E.q (middle 0 x) = A (E.q x))
    (onDiag : diagonal 0 = S.toLinearMap)
    (natural : ∀ x, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      a z • middle z (E.j x) = (b z * v z) • E.j (diagonal z x)) :
    Normalized E θ a b S A where
  middle := middle
  diagonal := fun z => v z • diagonal z
  reg := reg
  regSub := fun x ℓ => by
    have h := hv.mul (regSub x ℓ)
    refine h.congr (Eventually.of_forall fun z => ?_)
    simp [LinearMap.smul_apply, map_smul, smul_eq_mul]
  normalized := normalized
  onQuot := onQuot
  onDiag := by rw [hv0, one_smul, onDiag]
  natural := fun x => (natural x).mono fun z hz => by
    rw [hz, LinearMap.smul_apply, map_smul, smul_smul]

/-- The induction side from normalized families `middle`, `diagonal` with normalizing
factors `rm`, `rd`. The unnormalized operators `rm z • middle z` and `rd z • diagonal z`
commute with `E.j` near `0`. The factors satisfy `a * rd = b * v * rm` near `0` for a
scalar function `v` analytic at `0` with `v 0 = 1`, and `rm` does not vanish near `0`. -/
def ofFactors {E : MixedTransition.Extension δ I π} {θ : G ≃* G} {a b : ℂ → ℂ}
    {S : U ≃ₗ[ℂ] U} {A : W ≃ₗ[ℂ] W}
    (middle : ℂ → Module.End ℂ V) (diagonal : ℂ → Module.End ℂ U) (rm rd v : ℂ → ℂ)
    (reg : MixedTransition.Regular middle) (regSub : MixedTransition.Regular diagonal)
    (hv : AnalyticAt ℂ v 0) (hv0 : v 0 = 1)
    (normalized : ∀ g x, middle 0 (I g x) = I (θ g) (middle 0 x))
    (onQuot : ∀ x, E.q (middle 0 x) = A (E.q x))
    (onDiag : diagonal 0 = S.toLinearMap)
    (unnormalized : ∀ x, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      rm z • middle z (E.j x) = rd z • E.j (diagonal z x))
    (ratio : ∀ᶠ z in 𝓝[≠] (0 : ℂ), a z * rd z = b z * v z * rm z)
    (hrm : ∀ᶠ z in 𝓝[≠] (0 : ℂ), rm z ≠ 0) :
    Normalized E θ a b S A :=
  ofScaled middle diagonal v reg regSub hv hv0 normalized onQuot onDiag fun x =>
    ((unnormalized x).and (ratio.and hrm)).mono fun z ⟨hz, hr, hne⟩ => by
      have h : middle z (E.j x) = (rm z)⁻¹ • rd z • E.j (diagonal z x) := by
        rw [← hz, smul_smul, inv_mul_cancel₀ hne, one_smul]
      rw [h, smul_smul, smul_smul]
      congr 1
      rw [mul_assoc, mul_comm (rm z)⁻¹, ← mul_assoc, hr, mul_assoc, mul_inv_cancel₀ hne,
        mul_one]

end MixedOperators.Normalized

namespace MixedSign

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The normalizing factor of the mixed comparison does not vanish on a punctured
neighbourhood of `0`. -/
theorem normalizer_eventually_ne_zero (lift : Option (QuadraticWeilLift F E))
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E) {n : ℕ} {d : Fin n → ℕ}
    (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin n)
    (A : ARep nonarchimedean (weilSubgroup F E) (d k)) :
    ∀ᶠ z in 𝓝[≠] (0 : ℂ), normalizer lift ψ μ X k A z ≠ 0 := by
  have h : ∀ j ∈ Finset.univ.erase k, ∀ᶠ z in 𝓝[≠] (0 : ℂ),
      MixedCross.gamma ψ μ (swapRep (X j)) (MixedCross.conjRep lift A) z ≠ 0 :=
    fun j _ => Parameter.normalizedGamma_eventually_ne_zero _ ψ μ 0
  filter_upwards [(Filter.eventually_all_finset _).2 h] with z hz
  exact inv_ne_zero (Finset.prod_ne_zero_iff.2 hz)

end MixedSign

namespace MixedOperators

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}

/-- The normalized induction `P|det|^s × Q|det|^t` to `GL_N(E)` from the upper block
parabolic of the ordered two-block shape `(a, b)`, `a + b = N`. -/
abbrev pairModel {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (P : MixedSign.Space.{u, max u l} F E a) (Q : MixedSign.Space.{u, max u l} F E b)
    (s t : ℂ) : MixedSign.Space.{u, max u l} F E N :=
  NormalizedIntertwining.induced (fieldData F E) (GeneralLinear.BlockShape.ofPair a b ha hb h)
    (Fin.cases P (Fin.cases Q finZeroElim)) ![s, t]

/-- The map `P × Q → P × Q'` of normalized inductions at exponents `0` induced by the
identity of `P` and by the intertwining map `f : Q → Q'`. -/
def pairMap {N a b : ℕ} (ha : 0 < a) (hb : 0 < b) (h : a + b = N)
    (P : MixedSign.Space.{u, max u l} F E a) {Q Q' : MixedSign.Space.{u, max u l} F E b}
    (f : letI := (fieldData F E).topology; Q.representation.IntertwiningMap Q'.representation) :
    letI := (fieldData F E).topology
    (pairModel ha hb h P Q 0 0).representation.IntertwiningMap
      (pairModel ha hb h P Q' 0 0).representation :=
  letI := (fieldData F E).topology
  let π : NormalizedIntertwining.Blocks.{u, max u l} (fieldData F E)
      (GeneralLinear.BlockShape.ofPair a b ha hb h) := Fin.cases P (Fin.cases Q finZeroElim)
  let π' : NormalizedIntertwining.Blocks.{u, max u l} (fieldData F E)
      (GeneralLinear.BlockShape.ofPair a b ha hb h) := Fin.cases P (Fin.cases Q' finZeroElim)
  NormalizedIntertwining.inducedBlockMap (π := π) (π' := π')
    (Fin.cases (motive := fun i => (π i).representation.IntertwiningMap (π' i).representation)
      (Representation.IntertwiningMap.id P.representation)
      (Fin.cases
        (motive := fun i => (π i.succ).representation.IntertwiningMap (π' i.succ).representation)
        f finZeroElim))
    ![0, 0]

end MixedOperators

/-- AGIKMS Proposition 4.5.2, proof of the inductive step (the normalized operators), on
`GL_N(E)`, `N = ∑ j, d j`, when the family `X` has a block besides the mixed block `X k`.
Write `ψ̂'` for the swapped blocks other than `k`, `φ₀` for the base of the shape of `X k`,
and `ψ₀ᴬ` for the diagonal restriction of `X k`. Let `hat`, `low`, `base`, `sub` and `tgt`
be the representations with Arthur's actions of `ψ̂'`, `ψ₀ᴬ`, `swap φ₀`, of the family with
`X k` replaced by `ψ₀ᴬ`, and of the swapped family. Let `Î₀` be the normalized induction of
`base|det|^{-1/2} ⊠ base|det|^{1/2}`. Take a nonsplit extension of `tgt` by `sub` with middle
term `hat × Î₀`, whose inclusion is an isomorphism `sub ≅ hat × low` followed by the map
induced by an intertwining map `low → Î₀`. Then normalized holomorphic families on the
middle term and on `sub`, with factors the normalizers at the swapped and diagonal mixed
blocks, give the induction side of the comparison with `S` Arthur's action on `sub` and `A`
Arthur's action on `tgt`. -/
def MixedNormalizedStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E),
    CommonClosureSpectral.IsSelfDual F E ψ μ →
    ∀ {m : ℕ} {d : Fin (m + 1) → ℕ}
      (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin (m + 1)) {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    (∀ j, j ≠ k → TemperedA (X j)) →
    ∀ (hX : MixedOperators.Shape (X k)), (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (_hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (tgt : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j)))
      (sub : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (Function.update (fun j => swapRep (X j)) k (diagonalA (X k))))
      (hat : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (fun j : Fin m => swapRep (X (k.succAbove j))))
      (low : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => diagonalA (X k)))
      (base : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep hX.base))
      (h₁ : 0 < ∑ j : Fin m, d (k.succAbove j)) (h₂ : 0 < ∑ _ : Fin 1, d k)
      (h : (∑ j : Fin m, d (k.succAbove j)) + ∑ _ : Fin 1, d k = ∑ j, d j)
      (h₃ : 0 < ∑ _ : Fin 1, hX.e)
      (h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ _ : Fin 1, d k)
      (j₀ : letI := (fieldData F E).topology
        low.rep.representation.IntertwiningMap
          (MixedOperators.pairModel h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation)
      (ι : letI := (fieldData F E).topology
        sub.rep.representation.Equiv
          (MixedOperators.pairModel h₁ h₂ h hat.rep low.rep 0 0).representation)
      (ext : letI := (fieldData F E).topology
        MixedTransition.Extension sub.rep.representation
          (MixedOperators.pairModel h₁ h₂ h hat.rep
            (MixedOperators.pairModel h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)) 0 0).representation
          tgt.rep.representation),
      (∀ x, ext.j x = MixedOperators.pairMap h₁ h₂ h hat.rep j₀ (ι x)) →
      Nonempty (MixedOperators.Normalized ext (glTwist σ (∑ j, d j) hσ)
        (MixedSign.normalizer lift ψ μ X k (swapRep (X k)))
        (MixedSign.normalizer lift ψ μ X k (diagonalA (X k))) sub.action tgt.action)

/-- AGIKMS Proposition 4.5.2, proof of the inductive step (the normalized operators), on
`GL_N(E)`, `N = ∑ j, d j`, when the family `X` is the single mixed block `X k`. With `base`,
`sub` and `tgt` the representations with Arthur's actions of `swap φ₀`, of the diagonal
restriction `ψ₀ᴬ` of `X k` and of the swapped family, and `Î₀` the normalized induction of
`base|det|^{-1/2} ⊠ base|det|^{1/2}`, every nonsplit extension of `tgt` by `sub` with middle
term `Î₀` carries the induction side of the comparison with `S` Arthur's action on `sub` and
`A` Arthur's action on `tgt`. Both normalizers are empty products here. -/
def MixedNormalizedSingleStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    (lift : Option (QuadraticWeilLift F E)) (_base : lift = none → E = baseExtension F)
    (ψ : AdditiveCharacter F E) (μ : HaarMeasure F E),
    CommonClosureSpectral.IsSelfDual F E ψ μ →
    ∀ {d : Fin 1 → ℕ} (X : ∀ j, ARep nonarchimedean (weilSubgroup F E) (d j)) (k : Fin 1)
      {ε : ℂ},
    (∀ j, HasParity (match lift with
      | none => ConjugationData.untwisted _
      | some q => q.aData) (X j).val ε) →
    ∀ (hX : MixedOperators.Shape (X k)), (∀ j, 0 < d j) →
    ∀ (σ : E.field ≃ₐ[F.Carrier] E.field) (hσ : σ * σ = 1)
      (_hc : letI := (fieldData F E).topology; Continuous σ),
    (σ = 1 ↔ lift = none) →
    ∀ (ψW : AdditiveCharacter F E), (∀ x, ψW (σ x) = ψW x) →
    ∀ (c : Correspondence.FullMap.{u,t,max u l} (E.asPadicField (p := p))),
    Correspondence.IsFullCorrespondence (E.asPadicField (p := p)) c →
    ∀ (tgt : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun j => swapRep (X j)))
      (sub : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c
        (Function.update (fun j => swapRep (X j)) k (diagonalA (X k))))
      (base : MixedOperators.ArthurRow.{u,t,l} σ hσ ψW c (fun _ : Fin 1 => swapRep hX.base))
      (h₃ : 0 < ∑ _ : Fin 1, hX.e)
      (h₀ : (∑ _ : Fin 1, hX.e) + ∑ _ : Fin 1, hX.e = ∑ j, d j)
      (ext : letI := (fieldData F E).topology
        MixedTransition.Extension sub.rep.representation
          (MixedOperators.pairModel h₃ h₃ h₀ base.rep base.rep (-(1 / 2)) (1 / 2)).representation
          tgt.rep.representation),
      Nonempty (MixedOperators.Normalized ext (glTwist σ (∑ j, d j) hσ)
        (MixedSign.normalizer lift ψ μ X k (swapRep (X k)))
        (MixedSign.normalizer lift ψ μ X k (diagonalA (X k))) sub.action tgt.action)

end Langlands.Endoscopy.CoTempered
