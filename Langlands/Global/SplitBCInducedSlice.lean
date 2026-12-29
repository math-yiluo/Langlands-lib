import Langlands.Global.SplitBCLeviBlocks
import Langlands.Global.SplitBCSameLeviIntertwining
import Langlands.Global.AdelicSquareIntegrableInducedForms
import Langlands.Automorphic.GroupSchemeQuotientL2

/-!
# Forms induced from a discrete automorphic representation of a standard Levi subgroup

Let `G = splitBC K b n` be the split group `Sp_{2n}` or `SO_{2n+1}` over a number field `K`, `c`
cuts of `n` with standard Levi subgroup `M = GL_{n_1} × ⋯ × GL_{n_r} × G_-`, and `P ∈ 𝒫(M)` the
block parabolic of a chamber weight `e`. Given, for every block `k`, a space `Π_k` of `L²` classes
on the positive-central rational quotient of `GL_{n_k}`, and a space `P_-` of `L²` classes on that
of `G_-`, `IsInducedFromSlices` tests the following conditions on `φ`.
It is left invariant under `N_P(𝔸_K)`, and for every `x ∈ G(𝔸_K)` the
function `(g, h) ↦ δ_P(ι(g, h))^{-1/2} φ(ι(g, h) x)` on `(∏_k GL_{n_k}(𝔸_K)) × G_-(𝔸_K)` is a
finite sum of products `∏_k f_k(g_k) · f_-(h)` of continuous functions on the quotients whose
classes lie in `Π_k` and `P_-`. Here `ι = adelicLeviHom K b c` is the block map of
`Langlands.Global.SplitBCLeviBlocks`. For the split central data of the globalization
statements the measures have full support. Then continuous representatives are unique
and the test gives the normalized slice condition for the automorphic inducing spaces.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.ClassicalMatrixModel

open _root_.Langlands.GroupScheme _root_.Langlands.Endoscopy
open _root_.Langlands.Global _root_.Langlands.Global.AdelicGroupPoints
open _root_.Langlands.Automorphic.GroupSchemeFunctions _root_.Langlands.Global.PositiveRealTorus

local instance inducedSliceGeneralLinearIsAffine (K : Type u) [Field K] (m : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin m) (CommRingCat.of K)

local instance inducedSliceGeneralLinearSmooth (K : Type u) [Field K] (m : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin m) (CommRingCat.of K)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin m) (CommRingCat.of K)

/-- The block parabolic of weights `e` is locally of finite type: it is a closed subscheme of
`splitBC K b n`. -/
instance locallyOfFiniteType_chamberParabolic (K : Type u) [Field K] (b : SplitBC.Family)
    (n : ℕ) (e : SplitBC.Index b n → ℤ) :
    LocallyOfFiniteType (chamberParabolic K b n e).X.hom := by
  rw [← Over.w (chamberParabolicHom K b n e).hom.hom]
  infer_instance

variable {K : Type u} [Field K] [NumberField K] {b : SplitBC.Family} {n : ℕ}
  {c : EvenOrthogonal.Cuts n} {e : SplitBC.Index b n → ℤ}

/-- The points of `P(𝔸_K)`, `P` the block parabolic of the chamber weight `e`, given by a family
of blocks and a point of `G_-`: `adelicLeviHom K b c` followed by the inclusion
`chamberLeviHom he : M ⟶ P`. -/
def chamberLeviPoint (he : IsChamberWeight K b n c e) :
    ((∀ k : c.ends,
        AdelicGroupPoints K (GeneralLinear.groupScheme (Fin (c.width k)) (CommRingCat.of K))) ×
      AdelicGroupPoints K (splitBC K b (n - c.last))) →*
      AdelicGroupPoints K (chamberParabolic K b n e) :=
  (map K _ _ (chamberLeviHom he)).toMonoidHom.comp (adelicLeviHom K b c)

/-- **Pointwise test for normalized slices.** For a chamber weight `e` of the cuts `c` with
block parabolic `P`, spaces `PiGL k` of `L²` classes on the positive-central rational quotients of
`GL_{c.width k}` and a space `Pm` of `L²` classes on that of `G_- = splitBC K b (n - c.last)`,
use the maps `iGL k` and `im` from commutative group schemes and the pushforwards of
the norm-one quotient measures. The conditions on `φ` are as follows.

1. `φ (u x) = φ x` for every `u` in the unipotent radical `N_P(𝔸_K)` and every `x`;
2. for every `x ∈ G(𝔸_K)` there are `s` and continuous functions `f α k` on the quotients of the
   `GL_{c.width k}` and `fm α` on that of `G_-` (`α < s`), with `L²` classes in `PiGL k` and in `Pm`,
   such that for every family `g` of blocks and every `h ∈ G_-(𝔸_K)`,
   `φ(ι(g, h) x) = δ_P(ι(g, h))^{1/2} ∑_α (∏_k f α k [g k]) · fm α [h]`, with
   `ι(g, h) = chamberLeviPoint he (g, h)` and `δ_P^{1/2} = parameterPower K P ρ_P`. -/
def IsInducedFromSlices (he : IsChamberWeight K b n c e)
    (TGL : c.ends → CommGroupScheme (Spec (CommRingCat.of K)))
    (iGL : ∀ k, (TGL k).toGrp ⟶ GeneralLinear.groupScheme (Fin (c.width k)) (CommRingCat.of K))
    (PiGL : ∀ k, Submodule ℂ (QuotientL2 K _ (TGL k) (iGL k)
      (positiveRationalQuotientHaarMeasure K _ (TGL k) (iGL k))))
    (Tm : CommGroupScheme (Spec (CommRingCat.of K))) (im : Tm.toGrp ⟶ splitBC K b (n - c.last))
    (Pm : Submodule ℂ (QuotientL2 K _ Tm im
      (positiveRationalQuotientHaarMeasure K (splitBC K b (n - c.last)) Tm im)))
    (φ : AdelicGroupPoints K (splitBC K b n) → ℂ) : Prop :=
  (∀ (y : AdelicGroupPoints K (chamberUnipotent K b n e)) (x : AdelicGroupPoints K (splitBC K b n)),
      φ (map K _ _ (chamberParabolicHom K b n e) (map K _ _ (chamberUnipotentHom K b n e) y) * x) =
        φ x) ∧
    ∀ x : AdelicGroupPoints K (splitBC K b n), ∃ (s : ℕ)
      (f : Fin s → ∀ k, C(PositiveRationalQuotient K
        (GeneralLinear.groupScheme (Fin (c.width k)) (CommRingCat.of K)) (TGL k) (iGL k), ℂ))
      (fm : Fin s → C(PositiveRationalQuotient K (splitBC K b (n - c.last)) Tm im, ℂ)),
      (∀ α k, ∃ y ∈ PiGL k,
        (y : PositiveRationalQuotient K _ (TGL k) (iGL k) → ℂ)
          =ᵐ[positiveRationalQuotientHaarMeasure K _ (TGL k) (iGL k)] f α k) ∧
      (∀ α, ∃ y ∈ Pm,
        (y : PositiveRationalQuotient K _ Tm im → ℂ)
          =ᵐ[positiveRationalQuotientHaarMeasure K _ Tm im] fm α) ∧
      ∀ (g : ∀ k : c.ends,
          AdelicGroupPoints K (GeneralLinear.groupScheme (Fin (c.width k)) (CommRingCat.of K)))
        (h : AdelicGroupPoints K (splitBC K b (n - c.last))),
        φ (map K _ _ (chamberParabolicHom K b n e) (chamberLeviPoint he (g, h)) * x) =
          parameterPower K (chamberParabolic K b n e)
              (halfModulusParameter K (chamberParabolic K b n e)) (chamberLeviPoint he (g, h)) *
            ∑ α, (∏ k, f α k (LeftCosetSpace.mk _ (g k))) * fm α (LeftCosetSpace.mk _ h)

end Langlands.Global.ClassicalMatrixModel
