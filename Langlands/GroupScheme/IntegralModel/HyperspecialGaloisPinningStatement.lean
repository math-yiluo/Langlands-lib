import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.IntegralModel.UnramifiedSplitMaximalTorus
import Langlands.GroupScheme.IntegralModel.BaseChange
import Langlands.GroupScheme.IntegralModel.Iso
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.GroupScheme.SplitExistence.Opposite
import Langlands.GroupScheme.Lie.WeightSupportGalois
import Langlands.GroupScheme.Torus.LatticeGalois
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.NumberTheory.LocalField.Basic

/-!
# Galois-stable pinnings and an integral pinned automorphism of a hyperspecial model

The proposition `Langlands.GroupScheme.IntegralModel.HyperspecialGaloisPinningStatement`
concerns a connected reductive group `G` over a nonarchimedean local field `F` and a model `M`
of `G` over `𝒪[F]` whose special fibre is connected reductive. It asserts that there are:

* a maximal split torus of the model: a split `𝒪[F]`-torus `S` with a closed embedding
  `jS : S → M` whose special fibre and generic fibre `i = M.genericTorusMap S jS` are maximal
  split tori;
* a commutative group scheme `T` over `F` with a homomorphism `j : T → G` through which `i`
  factors;
* a finite Galois extension `E/F` and a domain `A` with fraction field `E` over `𝒪[F]` such
  that `A ∩ F = 𝒪[F]` inside `E`;
* a split pinning `p` of `G_E` whose torus is `T_E` and whose torus inclusion is `j_E`, with base
  `b`, and a root pinning `Y` of the opposite base `-b`, such that the canonical semilinear
  Galois action on the Lie algebra of `G_E` permutes the simple-root vectors of `p` and permutes
  those of `Y`;
* an automorphism `ψ` of `G_E` that inverts the torus of `p`, carries the vector of `p` at each
  simple root `α` of `b` to the vector of `Y` at `-α`, and is the generic fibre of an
  automorphism of the model `M_A` obtained from `M` by extending the coefficients to `A`.

This is the integral input of the classical construction of an automorphism of a hyperspecial
model inverting a maximal split torus, of which it isolates the ingredients that are not Galois
descent. A model with connected reductive fibres over the complete discrete valuation ring
`𝒪[F]` is a reductive group scheme; it is quasi-split and splits over a finite étale extension
(Conrad, *Reductive group schemes* (2014), Corollary 5.2.14), hence over the ring of integers `A`
of a finite unramified Galois extension `E/F`. Its geometric fibres all have the same root datum
`R`, and by Conrad's Propositions 7.2.11 and 7.2.12 it is a twist of the split group with datum
`R` through the automorphisms defined by a pinning; over `A` its Borel pair and the opposite
Borel pair therefore have pinnings whose simple-root generators are permuted by the Galois
action. One may take `T` to be the generic fibre of the centralizer of `S`, a maximal torus of
the quasi-split model. The pinned Isomorphism Theorem over `A` (Conrad, Theorem 6.1.17) lifts
the negation of the based root datum, which sends `b` to `-b`, from the integral pinning of `b`
to that of `-b`, to an automorphism of `M_A`; its generic fibre is `ψ`, and `Y` is the generic
fibre of the integral pinning of `-b`. The proposition asserts the existence of `Y` and `ψ`
together: not every root pinning of `-b` admits an automorphism `ψ` with the integral condition.
For a split semisimple group with the linked dual pinning of `-b`, the construction specializes
to Conrad's construction of a Chevalley involution in Exercise 7.3.6(i). The Galois descent of
`ψ` to an automorphism of `G` over `F` is a separate step, not part of this proposition. This
file states the proposition and does not prove it.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel
open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence

namespace Langlands.GroupScheme.IntegralModel

local instance hyperspecialGaloisPinningBaseChangeAffine {k K : Type u} [Field k] [Field K]
    [Algebra k K] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

/-- For a connected reductive group `G` over a nonarchimedean local field `F` and a model `M` of
`G` over `𝒪[F]` with connected reductive special fibre, there are a split `𝒪[F]`-torus `S` with
a closed embedding `jS : S → M` whose special and generic fibres are maximal split tori, a
commutative group scheme `T` over `F` with `j : T → G` through which the generic fibre
`M.genericTorusMap S jS` factors, a finite Galois extension `E/F` with a domain `A` over `𝒪[F]`
whose fraction field is `E` and with `A ∩ F = 𝒪[F]`, a split pinning `p` of `G_E` with torus
inclusion `T_E → G_E` given by `j_E`, and a root pinning `Y` of the opposite base, both with
Galois-stable sets of simple-root vectors, and an automorphism `ψ` of `G_E` inverting the torus
of `p`, sending the vector of `p` at each simple root `α` to the vector of `Y` at `-α`, and
extending to an automorphism of the model `M_A`. -/
def HyperspecialGaloisPinningStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G),
    IsConnectedReductive
      ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj M.group) →
    haveI : IsAffineHom G.X.hom := hG.isAffineHom
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of ↥𝒪[F]))) (jS : S.toGrp ⟶ M.group),
      IsSplitTorus S.toGrp ∧ IsClosedSubgroup jS ∧
      IsMaximalSplitTorus
        (T := (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).obj S)
        ((GroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] 𝓀[F])).map jS) ∧
      IsMaximalSplitTorus (M.genericTorusMap S jS) ∧
      ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G)
        (s : (CommGroupScheme.baseChange (Spec.algebraMap ↥𝒪[F] F)).obj S ⟶ T),
        CommGroupScheme.groupHom s ≫ j = M.genericTorusMap S jS ∧
        ∃ (E A : Type u) (_ : Field E) (_ : CommRing A) (_ : IsDomain A) (_ : Algebra F E)
          (_ : Algebra ↥𝒪[F] A) (_ : Algebra A E) (_ : IsFractionRing A E)
          (_ : Algebra ↥𝒪[F] E) (_ : IsScalarTower ↥𝒪[F] A E) (_ : IsScalarTower ↥𝒪[F] F E)
          (_ : FiniteDimensional F E) (_ : IsGalois F E),
          (∀ x : F, algebraMap F E x ∈ Set.range (algebraMap A E) ↔
            x ∈ Set.range (algebraMap ↥𝒪[F] F)) ∧
          ∃ (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap F E)).obj G))
            (eT : p.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F E)).obj T)
            (Y : RootPinning p.inclusion p.rootDatum (negBase p.base))
            (ψ : (GroupScheme.baseChange (algebraBaseMap F E)).obj G ≅
              (GroupScheme.baseChange (algebraBaseMap F E)).obj G),
            p.inclusion = CommGroupScheme.groupHom eT.hom ≫
              (GroupScheme.baseChange (algebraBaseMap F E)).map j ∧
            (∀ (σ : E ≃ₐ[F] E) (a : p.base.support), ∃ a' : p.base.support,
              Lie.baseChangeGaloisEquiv F E G σ (p.pinning.rootVector a) =
                p.pinning.rootVector a') ∧
            (∀ (σ : E ≃ₐ[F] E) (a : (negBase p.base).support),
              ∃ a' : (negBase p.base).support,
                Lie.baseChangeGaloisEquiv F E G σ (Y.rootVector a) = Y.rootVector a') ∧
            p.inclusion ≫ ψ.hom = CommGroupScheme.groupHom (-𝟙 p.torus) ≫ p.inclusion ∧
            (∀ a : (negBase p.base).support,
              Lie.targetMapLinear ψ.hom (CommRingCat.of E)
                  (p.pinning.rootVector (ChevalleyData.negSimple a)) =
                Y.rootVector a) ∧
            Nonempty ((M.baseChange A E).Iso (M.baseChange A E) ψ)

end Langlands.GroupScheme.IntegralModel
