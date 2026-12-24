import Langlands.Endoscopy.Rigid.RefinedDatumStatement
import Langlands.GroupScheme.AlgebraicFundamentalGroupComparisonProof
import Langlands.GroupScheme.AlgebraicFundamentalGroupMapProof
import Langlands.GroupScheme.Descent.ClosedSubgroups
import Langlands.GroupScheme.Torus.MaximalBaseChangeReflection
import Langlands.GroupScheme.Torus.SplittingAssembly

/-! # A refined endoscopic datum has trivial cocycle (Kaletha 2016, §5.3) -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Rigid

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme GroupScheme.AlgebraicFundamentalGroup
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Generic Langlands.Endoscopy.Data
open Langlands.Endoscopy.TransferFactor

universe u v

section Pinned

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]

/-- The torus of pinning data is a maximal torus of `H` over `F`: its base change to `K` is a
maximal torus, and closed immersions descend along `Spec K → Spec F`. -/
theorem galoisPinning_isMaximalTorus (d : GaloisPinningData F K H) :
    IsMaximalTorus d.inclusion := by
  have hT : IsTorus d.torus.toGrp := ⟨K, inferInstance, inferInstance, d.isSplitTorus⟩
  let : IsAffine d.torus.X.left := SplittingAssembly.isAffine_of_isTorus _ hT
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : Flat (algebraBaseMap F K) := (fieldExtension_fpqc F K).2.1
  let : Surjective (algebraBaseMap F K) := (fieldExtension_fpqc F K).1
  have hi := IsClosedSubgroup.of_baseChange_of_isAffine (algebraBaseMap F K) d.isMaximalTorus.2.1
  exact IsMaximalTorus.of_baseChange hi d.isMaximalTorus

/-- The presentation of `π₁(H)` by the torus `T̄` of the pinning data, with the derived cover of
the chosen presentation. -/
def pinnedChoice (d : GaloisPinningData F K H) (hH : IsConnectedReductive H) : Choice F H :=
  { chosenChoice F H hH with
    torus := d.torus
    inclusion := d.inclusion
    isMaximal := galoisPinning_isMaximalTorus d }

namespace IsPinnedProjection

variable [IsSepClosure F K] {d : GaloisPinningData F K H} {hH : IsConnectedReductive H}
  {p : cocharacterLattice d.toSplitPinning.torus →ₗ[ℤ] fundamentalGroup F H K hH}

/-- A pinned projection is the canonical comparison from the presentation `pinnedChoice` to the
chosen presentation, composed with the quotient map. -/
theorem eq_comparison (hp : IsPinnedProjection d hH p) (ν : cocharacterLattice d.toSplitPinning.torus) :
    p ν = (pinnedChoice d hH).comparison K (chosenChoice F H hH)
      ((pinnedChoice d hH).projection K ν) := by
  obtain ⟨g, e, he, hpe⟩ := hp
  rw [hpe ν]
  exact (((algebraicFundamentalGroupComparison F K H hH).1 (pinnedChoice d hH)
    (chosenChoice F H hH)).2.2.2.2 g e he ν).symm

/-- A pinned projection is Galois equivariant: `p(σ ν) = σ p(ν)`. -/
theorem galois (hp : IsPinnedProjection d hH p) (σ : K ≃ₐ[F] K)
    (ν : cocharacterLattice d.toSplitPinning.torus) :
    p (cocharacterLattice.galoisRepresentation F K d.torus σ ν) =
      fundamentalGroupGalois F H K hH σ (p ν) := by
  rw [hp.eq_comparison, hp.eq_comparison]
  exact ((algebraicFundamentalGroupComparison F K H hH).1 (pinnedChoice d hH)
    (chosenChoice F H hH)).2.2.2.1 σ ((pinnedChoice d hH).projection K ν)

end IsPinnedProjection

end Pinned

section Center

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsSepClosure F K]

/-- The image of `ṡ ∈ Z(Ĝ̄)⁺` in `Z(Ĝ)` is `Γ`-fixed (the first part of
`CenterImageStatement`): the map `π₁(G) → π₁(Ḡ)` is Galois equivariant and `σ x - x` lies in
`I π₁(G)` for `x` in its image. -/
theorem centerImage_isGaloisFixedCenter {X : ReductiveObject F} {hX : X.IsValid K}
    (s : ReductiveDualPlus hX) : IsGaloisFixedCenter (centerImage s) := by
  intro σ m
  have hmap : fundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar X.q
      (fundamentalGroupGalois F X.G K hX.reductive σ m) =
        fundamentalGroupGalois F X.Gbar K hX.reductive_bar σ
          (fundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar X.q m) :=
    (algebraicFundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar
      (chosenChoice F X.G hX.reductive) (chosenChoice F X.Gbar hX.reductive_bar) X.q).2.2.1 σ m
  change s (Multiplicative.ofAdd ((augmentationImageRed hX).mkQ
      (fundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar X.q
        (fundamentalGroupGalois F X.G K hX.reductive σ m)))) =
    s (Multiplicative.ofAdd ((augmentationImageRed hX).mkQ
      (fundamentalGroupMap F K X.G X.Gbar hX.reductive hX.reductive_bar X.q m)))
  rw [hmap, Submodule.mkQ_apply, Submodule.mkQ_apply,
    (Submodule.Quotient.eq (augmentationImageRed hX)).mpr (Submodule.subset_span ⟨σ, m, rfl⟩)]

/-- The element `χ ∘ p` of the dual torus attached to a `Γ`-fixed character `χ` of `π₁(H)` is
fixed by the Galois action on the dual torus. -/
theorem dualAct_pinnedCenter {W : Type v} [Group W] (q : W →* (K ≃ₐ[F] K))
    {H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom H.X.hom]
    {d : GaloisPinningData F K H} {hH : IsConnectedReductive H}
    {p : cocharacterLattice d.toSplitPinning.torus →ₗ[ℤ] fundamentalGroup F H K hH}
    (hp : IsPinnedProjection d hH p) (χ : Multiplicative (fundamentalGroup F H K hH) →* ℂˣ)
    (hχ : ∀ (σ : K ≃ₐ[F] K) (m : fundamentalGroup F H K hH),
      χ (Multiplicative.ofAdd (fundamentalGroupGalois F H K hH σ m)) = χ (Multiplicative.ofAdd m))
    (w : W) :
    dualAct q (cocharacterLattice.galoisRepresentation F K d.torus) w (pinnedCenter p χ) =
      pinnedCenter p χ := by
  refine MonoidHom.ext fun y => ?_
  change χ (Multiplicative.ofAdd (p (cocharacterLattice.galoisRepresentation F K d.torus (q w)⁻¹
      (Multiplicative.toAdd y)))) = χ (Multiplicative.ofAdd (p (Multiplicative.toAdd y)))
  rw [hp.galois]
  exact hχ _ _

end Center

/-- **Kaletha 2016, §5.3, p. 598.** The standard endoscopic datum underlying a refined endoscopic
datum has trivial cocycle, i.e. `s ∈ Z(Ĥ)^Γ`. -/
theorem refinedCocycle : RefinedCocycleStatement.{u, v} := by
  intro F K _ _ _ _ WF _ _ L D q XG _ _ dG jG xG XH _ _ hXH dH jH xH ℓ ζ s h w
  obtain ⟨p, hp, hps⟩ := h.image
  obtain ⟨g, hg, hconj, -⟩ := IsDualGroupData.galois h.endoscopic w
  have hfix := dualAct_pinnedCenter q hp (centerImage s) (centerImage_isGaloisFixedCenter s) w
  have hgs : g * D.s * g⁻¹ = D.s :=
    (congrArg (fun x => g * x * g⁻¹) hps.symm).trans
      (((hconj (pinnedCenter p (centerImage s))).trans (congrArg jH hfix)).trans hps)
  have hc := congrArg Prod.fst (D.conj (g, w) hg)
  simp only [Prod.fst_mul, Prod.fst_inv] at hc
  have hsg : D.s * g * D.s⁻¹ = g := by
    calc D.s * g * D.s⁻¹ = (g * D.s * g⁻¹) * g * D.s⁻¹ := by rw [hgs]
      _ = g := by group
  rw [hsg] at hc
  exact mul_eq_right.mp hc.symm

end Langlands.Endoscopy.Rigid
