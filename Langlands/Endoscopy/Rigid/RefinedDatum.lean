import Langlands.Endoscopy.Rigid.RefinedCenter
import Langlands.Endoscopy.TransferFactor.EndoscopicGroup

/-! # Refined endoscopic data (Kaletha 2016, §5.3) -/

noncomputable section

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor
open scoped _root_.CategoryTheory.MonObj Pointwise

universe u v

section Pinned

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]

/-- `p : X_*(T̄_K) → π₁(H)` is the canonical projection from the cocharacters of the torus `T̄` of
the splitting `d` to the algebraic fundamental group: it is induced by a conjugation `Int(g)`,
`g ∈ H(K)`, carrying `T̄_K` onto the torus of the chosen presentation of `π₁(H)`, followed by the
quotient by the coroots. -/
def IsPinnedProjection (d : GaloisPinningData F K H) (hH : IsConnectedReductive H)
    (p : cocharacterLattice d.toSplitPinning.torus →ₗ[ℤ] fundamentalGroup F H K hH) : Prop :=
  ∃ (g : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj H))
    (e : d.toSplitPinning.torus ≅
      (CommGroupScheme.baseChange (algebraBaseMap F K)).obj (chosenChoice F H hH).torus),
    (GroupScheme.baseChange (algebraBaseMap F K)).map d.inclusion ≫
        (((GroupScheme.baseChange (algebraBaseMap F K)).obj H).innerIso g).hom =
      CommGroupScheme.groupHom e.hom ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map (chosenChoice F H hH).inclusion ∧
    ∀ ν, p ν = (chosenChoice F H hH).projection K (ν ≫ e.hom)

/-- The element of the dual torus `T̂ = Hom(X_*(T̄_K), ℂ^×)` of the splitting given by a character
`χ` of `π₁(H)`, i.e. by an element of `Z(Ĥ)`: the composite of `χ` with `p`. -/
def pinnedCenter {d : GaloisPinningData F K H} {hH : IsConnectedReductive H}
    (p : cocharacterLattice d.toSplitPinning.torus →ₗ[ℤ] fundamentalGroup F H K hH)
    (χ : Multiplicative (fundamentalGroup F H K hH) →* ℂˣ) : PinnedDualTorus d :=
  χ.comp p.toAddMonoidHom.toMultiplicative

end Pinned

section Center

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]

/-- `zH : Z → H` is the canonical embedding into the endoscopic group `H` of the central subgroup
`zG : Z → G`: for every admissible embedding `f : T_H → T` of maximal tori, through which both
embeddings factor, `f` carries the copy of `Z` in `T_H` to the copy of `Z` in `T`. -/
def IsCanonicalCenterEmbedding (dG : GaloisPinningData F K G) (dH : GaloisPinningData F K H)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    {Z : GroupScheme (Spec (CommRingCat.of F))} (zG : Z ⟶ G) (zH : Z ⟶ H) : Prop :=
  ∀ (T TH : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) (iH : TH.toGrp ⟶ H)
    (f : TH ⟶ T) (zT : Z ⟶ T.toGrp) (zTH : Z ⟶ TH.toGrp),
    IsAdmissibleEmbedding dG dH ℓ i iH f → zT ≫ i = zG → zTH ≫ iH = zH →
      zTH ≫ CommGroupScheme.groupHom f = zT

/-- The isomorphism `β : H → H'` of quasi-split groups with splittings `dH`, `dH'` is dual to
conjugation by `g`: after conjugating by some `h ∈ H'(K)` it carries `T̄_{H,K}` to `T̄_{H',K}`
through `e`, and after conjugating by some `x ∈ Ĥ'` the conjugation by `g` carries the dual torus
`jH(T̂_H)` to `jH'(T̂_{H'})` through the dual of `e`. -/
def IsDualToConjugation {H' : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H'.X.hom]
    [LocallyOfFiniteType H'.X.hom] {n : ℕ} (dH : GaloisPinningData F K H)
    (jH : PinnedDualTorus dH →* ComplexGL n) (dH' : GaloisPinningData F K H')
    (jH' : PinnedDualTorus dH' →* ComplexGL n) (dual' : Subgroup (ComplexGL n))
    (g : ComplexGL n) (β : H ≅ H') : Prop :=
  ∃ (h : rationalPoints ((GroupScheme.baseChange (algebraBaseMap F K)).obj H'))
    (e : dH.toSplitPinning.torus ≅ dH'.toSplitPinning.torus) (x : ComplexGL n),
    (GroupScheme.baseChange (algebraBaseMap F K)).map dH.inclusion ≫
        (GroupScheme.baseChange (algebraBaseMap F K)).map β.hom ≫
          (((GroupScheme.baseChange (algebraBaseMap F K)).obj H').innerIso h).hom =
      CommGroupScheme.groupHom e.hom ≫ (GroupScheme.baseChange (algebraBaseMap F K)).map dH'.inclusion ∧
    x ∈ dual' ∧
    ∀ t : PinnedDualTorus dH',
      x * g * jH (t.comp (Preadditive.rightComp _ e.hom :
        cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dH'.toSplitPinning.torus).toMultiplicative) *
          g⁻¹ * x⁻¹ = jH' t

end Center

section Refined

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
  {WF : Type v} [Group WF] [TopologicalSpace WF] {L : MatrixLGroup WF}

/-- A refined endoscopic datum `(H, 𝓗, ṡ, η)` for the quasi-split group `G` and the finite central
subgroup `Z` (Kaletha 2016, §5.3), refining the standard endoscopic datum `D = (𝓗, s)`:

* `[Z → G]` is `XG`, with the `F`-splitting `dG` of `G` and its dual torus `jG`, simple root
  homomorphisms `xG` making `L` the L-group of `G`;
* `H` is `XH.G`, the endoscopic group of `D` with the `F`-splitting `dH` (`IsEndoscopicGroup`),
  and the dual tori match through `ℓ`;
* `Z` embeds canonically into `H` (`XH.Z` is identified with `XG.Z` by `ζ`), and `XH.Gbar` stands
  for `H̄ = H/Z`. This interpretation requires the fppf quotient by the range of `XH.z`,
  supplied by `ReductiveObject.IsValid.isFppfQuotient` in characteristic zero with `K` a
  separable closure. The central isogeny hypothesis in `RefinementExistsStatement` suffices
  for lifting and does not by itself specify the kernel.
* `ṡ ∈ Z(Ĥ̄)⁺` (`ReductiveDualPlus`) has image `s` in `Z(Ĥ)`, and `η(s)` is the element `D.s`. -/
structure IsRefinedEndoscopicDatum (D : StandardEndoscopicDatum L) (q : WF →* (K ≃ₐ[F] K))
    (XG : ReductiveObject F) [IsAffineHom XG.G.X.hom] [LocallyOfFiniteType XG.G.X.hom]
    (dG : GaloisPinningData F K XG.G) (jG : PinnedDualTorus dG →* ComplexGL L.n)
    (xG : dG.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (XH : ReductiveObject F) [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (jH : PinnedDualTorus dH →* ComplexGL L.n)
    (xH : dH.rootIndex → Multiplicative ℂ →* ComplexGL L.n)
    (ℓ : cocharacterLattice dH.toSplitPinning.torus →+ cocharacterLattice dG.toSplitPinning.torus)
    (ζ : XG.Z ≅ XH.Z) (s : ReductiveDualPlus hXH) : Prop where
  dualGroup : IsDualGroupData L.group dG q jG xG
  endoscopic : IsEndoscopicGroup D dH q jH xH
  dualTori : IsCompatibleDualTori dG dH jG jH ℓ
  center : IsCanonicalCenterEmbedding dG dH ℓ XG.z (ζ.hom ≫ XH.z)
  image : ∃ p, IsPinnedProjection dH hXH.reductive p ∧ jH (pinnedCenter p (centerImage s)) = D.s

/-- `g ∈ Ĝ` is an isomorphism of the (ordinary) endoscopic data `D = (H, 𝓗, s, η)` and
`D' = (H', 𝓗', s', η')` (Kaletha 2016, §5.3, p. 598): `g η(𝓗) g⁻¹ = η'(𝓗')`, and `β(s) = g s g⁻¹`
and `s'` agree modulo `Z(Ĥ')^{Γ,∘} · η'⁻¹(Z(Ĝ))`. Here `H'` is `XH'.G` with the `F`-splitting
`dH'` and dual torus `jH'`, and the elements of `Z(Ĥ')^{Γ,∘}` are the characters `χ` of `π₁(H')`
in `IsInFixedIdentityComponent`, placed in `Ĥ'` through `jH' ∘ pinnedCenter p'`. -/
def IsEndoscopicIsomorphism (D D' : StandardEndoscopicDatum L) {XH' : ReductiveObject F}
    [IsAffineHom XH'.G.X.hom] [LocallyOfFiniteType XH'.G.X.hom] (hXH' : XH'.IsValid K)
    (dH' : GaloisPinningData F K XH'.G) (jH' : PinnedDualTorus dH' →* ComplexGL L.untwisted.n)
    (g : ComplexGL L.untwisted.n) : Prop :=
  g ∈ L.dual ∧
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.untwisted.n) WF g) • D.group = D'.group ∧
    ∃ p', IsPinnedProjection dH' hXH'.reductive p' ∧
      ∃ χ : ReductiveCenterDual hXH', IsInFixedIdentityComponent χ ∧
        ∃ z : ComplexGL L.untwisted.n, z ∈ center L ∧
          g * D.s * g⁻¹ = z * jH' (pinnedCenter p' χ) * D'.s

/-- `g ∈ Ĝ` is an isomorphism of refined endoscopic data from `(H, 𝓗, ṡ, η)` to
`(H', 𝓗', ṡ', η')` (Kaletha 2016, §5.3, p. 599), with `H = XH.G`, `H' = XH'.G`, the central
subgroup `XG.Z` embedded through `ζ`, `ζ'`, and `ṡ = s`, `ṡ' = s'`:

* `g η(𝓗) g⁻¹ = η'(𝓗')`;
* the `F`-isomorphism `β : H → H'` determined by `Ad(g)` (`IsDualToConjugation`) respects the
  embeddings of `Z`, and `β̄ : H̄ → H̄'` is its lift to the quotients by `Z`;
* `β̄(ṡ)` and `ṡ'` are equal in `π₀(Z(Ĥ̄')⁺)`: on the torsion of `π₁(H̄')/I π₁(H')`, the character
  `ṡ'` agrees with `ṡ ∘ β̄⁻¹_*`. -/
def IsRefinedIsomorphism (D D' : StandardEndoscopicDatum L) (XG : ReductiveObject F)
    {XH : ReductiveObject F} [IsAffineHom XH.G.X.hom] [LocallyOfFiniteType XH.G.X.hom]
    (hXH : XH.IsValid K) (dH : GaloisPinningData F K XH.G)
    (jH : PinnedDualTorus dH →* ComplexGL L.untwisted.n)
    {XH' : ReductiveObject F} [IsAffineHom XH'.G.X.hom] [LocallyOfFiniteType XH'.G.X.hom]
    (hXH' : XH'.IsValid K) (dH' : GaloisPinningData F K XH'.G)
    (jH' : PinnedDualTorus dH' →* ComplexGL L.untwisted.n) (ζ : XG.Z ≅ XH.Z) (ζ' : XG.Z ≅ XH'.Z)
    (s : ReductiveDualPlus hXH) (s' : ReductiveDualPlus hXH') (g : ComplexGL L.untwisted.n) : Prop :=
  g ∈ L.dual ∧
    ConjAct.toConjAct (MonoidHom.inl (ComplexGL L.untwisted.n) WF g) • D.group = D'.group ∧
    ∃ (β : XH.G ≅ XH'.G) (βbar : XH.Gbar ≅ XH'.Gbar),
      IsDualToConjugation dH jH dH' jH' D'.dual g β ∧
      ζ.hom ≫ XH.z ≫ β.hom = ζ'.hom ≫ XH'.z ∧
      XH.q ≫ βbar.hom = β.hom ≫ XH'.q ∧
      ∀ m' : fundamentalGroup F XH'.Gbar K hXH'.reductive_bar,
        (augmentationImageRed hXH').mkQ m' ∈ Submodule.torsion ℤ (YbarPlusRed hXH') →
          s' (Multiplicative.ofAdd ((augmentationImageRed hXH').mkQ m')) =
            s (Multiplicative.ofAdd ((augmentationImageRed hXH).mkQ
              (fundamentalGroupMap F K XH'.Gbar XH.Gbar hXH'.reductive_bar hXH.reductive_bar
                βbar.inv m')))

end Refined

end Langlands.Endoscopy.Rigid
