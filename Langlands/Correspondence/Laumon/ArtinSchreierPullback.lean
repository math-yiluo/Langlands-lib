/-
The proof of `upperStar_map_constantSheafAdj_homEquiv_symm_comp` is adapted from the proof of
`AlgebraicGeometry.Scheme.upperStar_map_constantSheafAdj_homEquiv_symm_comp` in weil-conjectures,
`WeilConjectures/AlgebraicGeometry/Sites/GmConstantSheaf.lean` at commit
a25955cde4f85f67bef3149a6efc3efe20c22132, Copyright (c) 2026 Claude, released under the Apache 2.0
license. Modified in Langlands-lib, 28 November 2026: the sheaf `𝔾ₘ` of both schemes and the
comparison `g^* 𝔾ₘ ⟶ 𝔾ₘ` are replaced by arbitrary sheaves `G` on `Y`, `G'` on `X` and the
transpose of an arbitrary `γ : G ⟶ g_* G'`.
-/
import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.ArtinSchreierComparison
import WeilConjectures.AlgebraicGeometry.Sites.TorsorPullback
import WeilConjectures.AlgebraicGeometry.Sites.GaGmLowerStar
import WeilConjectures.SixFunctors.Etale.UpperLowerStar.CohomologyMapDelta

noncomputable section

universe u

/-!
# Pullback of the Artin–Schreier sequence

Let `g : X ⟶ Y` be a morphism of schemes on which the prime `p` vanishes. This module compares the
Artin–Schreier sequences `0 → ker ℘ → 𝔾ₐ → 𝔾ₐ → 0` (weil-conjectures's
`AlgebraicGeometry.Scheme.artinSchreierSequence`, `℘(x) = xᵖ - x`) of `Y` and `X` along the
pullback `g^*` of étale sheaves, and deduces that the connecting maps of their long exact
cohomology sequences commute with pullback of cohomology:

```
  H⁰(Y, 𝔾ₐ) ──δ──▶ H¹(Y, ker ℘) ≅ H¹(Y, ℤ/p)
     │                               │ constantZModPullback p g 1
     ▼                               ▼
  H⁰(X, 𝔾ₐ) ──δ──▶ H¹(X, ker ℘) ≅ H¹(X, ℤ/p)
```

where the left map is `Etale.cohomologyMap g` followed by the comparison `g^* 𝔾ₐ ⟶ 𝔾ₐ`, which on
global sections is `g.appTop`.

## Main statements

- `upperStar_map_constantZModToGaSheaf_comp`: `g^*` of the inclusion `ℤ/p ⟶ 𝔾ₐ` of `Y`, followed
  by `g^* 𝔾ₐ ⟶ 𝔾ₐ`, is the inclusion `ℤ/p ⟶ 𝔾ₐ` of `X` through `g^*(ℤ/p) ≅ ℤ/p`.
- `artinSchreierSequenceUpperStarMap`: the morphism from `g^*` of the Artin–Schreier sequence of
  `Y` to that of `X`.
- `constantZModPullback_map_δSucc`: the square above.
- `equiv₀_map_upperStarGaSheafToGaSheaf_cohomologyMap`: the left map is `g.appTop` on global
  sections.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry

namespace Langlands.Henniart.Laumon

variable {X Y : Scheme.{u}} (g : X ⟶ Y)

section Constant

/-- Pulling back a morphism `const M ⟶ G` on `Y` given by `ψ : M ⟶ G(Y)` and composing with
the transpose `g^* G ⟶ G'` of `γ : G ⟶ g_* G'` gives the morphism `const M ⟶ G'` on `X` given by
`M ⟶ G(Y) ⟶ (g_* G')(Y) = G'(X)`, through `g^* const M ≅ const M`. This generalizes
weil-conjectures's `AlgebraicGeometry.Scheme.upperStar_map_constantSheafAdj_homEquiv_symm_comp`,
stated there for `𝔾ₘ`, to arbitrary sheaves; the proof is adapted from that one. -/
theorem upperStar_map_constantSheafAdj_homEquiv_symm_comp
    {G : Sheaf Y.smallEtaleTopology AddCommGrpCat.{u + 1}}
    {G' : Sheaf X.smallEtaleTopology AddCommGrpCat.{u + 1}}
    (γ : G ⟶ (Etale.lowerStar AddCommGrpCat.{u + 1} g).obj G') {M : AddCommGrpCat.{u + 1}}
    (ψ : M ⟶ ((sheafSections Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
      (op (⊤_ Y.Etale))).obj G) :
    (Etale.upperStar AddCommGrpCat.{u + 1} g).map
        (((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1}
          terminalIsTerminal).homEquiv _ _).symm ψ) ≫
      ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).homEquiv _ _).symm γ =
    (Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1} g).hom.app M ≫
      ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1}
        terminalIsTerminal).homEquiv _ _).symm (ψ ≫
          ((sheafSections Y.smallEtaleTopology AddCommGrpCat.{u + 1}).obj
            (op (⊤_ Y.Etale))).map γ ≫
          (Etale.lowerStarCompSheafSectionsTerminalIso AddCommGrpCat.{u + 1} g).hom.app G') := by
  let adj := ((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1} terminalIsTerminal).comp
      (Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g)).ofNatIsoRight
    (Etale.lowerStarCompSheafSectionsTerminalIso AddCommGrpCat.{u + 1} g)
  apply (adj.homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_right, Scheme.upperStarConstantSheafIso,
    Adjunction.homEquiv_naturality_right, Adjunction.homEquiv_leftAdjointUniq_hom_app,
    ← Adjunction.homEquiv_unit, Equiv.apply_symm_apply, ← Adjunction.homEquiv_naturality_right]
  rw [Adjunction.homEquiv_ofNatIsoRight_apply]
  simp only [Adjunction.comp_homEquiv]
  erw [Equiv.trans_apply]
  erw [Adjunction.homEquiv_naturality_left]
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    Category.assoc]

end Constant

section ArtinSchreier

variable (p : ℕ) [Fact p.Prime] (hY : (p : Γ(Y, ⊤)) = 0) (hX : (p : Γ(X, ⊤)) = 0)

/-- `℘ : 𝔾ₐ ⟶ 𝔾ₐ` commutes with the pullback of functions `𝔾ₐ ⟶ g_* 𝔾ₐ`. -/
theorem gaArtinSchreier_comp_gaSheafToLowerStarGaSheaf :
    Y.gaArtinSchreier p hY ≫ Scheme.gaSheafToLowerStarGaSheaf g =
      Scheme.gaSheafToLowerStarGaSheaf g ≫
        (Etale.lowerStar AddCommGrpCat.{u + 1} g).map (X.gaArtinSchreier p hX) := by
  apply Sheaf.hom_ext
  ext V x
  apply ULift.ext
  change (pullback.fst V.unop.hom g).appTop ((ULift.down (α := Γ(V.unop.left, ⊤)) x) ^ p -
      ULift.down (α := Γ(V.unop.left, ⊤)) x) =
    ((pullback.fst V.unop.hom g).appTop (ULift.down (α := Γ(V.unop.left, ⊤)) x)) ^ p -
      (pullback.fst V.unop.hom g).appTop (ULift.down (α := Γ(V.unop.left, ⊤)) x)
  rw [map_sub, map_pow]

/-- `℘ : 𝔾ₐ ⟶ 𝔾ₐ` commutes with the comparison `g^* 𝔾ₐ ⟶ 𝔾ₐ`. -/
theorem upperStar_map_gaArtinSchreier_comp_upperStarGaSheafToGaSheaf :
    (Etale.upperStar AddCommGrpCat.{u + 1} g).map (Y.gaArtinSchreier p hY) ≫
        Scheme.upperStarGaSheafToGaSheaf g =
      Scheme.upperStarGaSheafToGaSheaf g ≫ X.gaArtinSchreier p hX := by
  apply ((Etale.upperStarLowerStarAdjunction AddCommGrpCat.{u + 1} g).homEquiv _ _).injective
  rw [Adjunction.homEquiv_naturality_left, Adjunction.homEquiv_naturality_right,
    Scheme.upperStarGaSheafToGaSheaf, Equiv.apply_symm_apply]
  exact gaArtinSchreier_comp_gaSheafToLowerStarGaSheaf g p hY hX

/-- The map `g^*(ker ℘_Y) ⟶ ker ℘_X` induced by the comparison `g^* 𝔾ₐ ⟶ 𝔾ₐ`. -/
def upperStarKernelGaArtinSchreierToKernel :
    (Etale.upperStar AddCommGrpCat.{u + 1} g).obj (kernel (Y.gaArtinSchreier p hY)) ⟶
      kernel (X.gaArtinSchreier p hX) :=
  kernel.lift _ ((Etale.upperStar AddCommGrpCat.{u + 1} g).map (kernel.ι _) ≫
      Scheme.upperStarGaSheafToGaSheaf g) (by
    rw [Category.assoc, ← upperStar_map_gaArtinSchreier_comp_upperStarGaSheafToGaSheaf g p hY hX,
      ← Category.assoc, ← Functor.map_comp, kernel.condition, Functor.map_zero, zero_comp])

@[reassoc]
theorem upperStarKernelGaArtinSchreierToKernel_ι :
    upperStarKernelGaArtinSchreierToKernel g p hY hX ≫ kernel.ι (X.gaArtinSchreier p hX) =
      (Etale.upperStar AddCommGrpCat.{u + 1} g).map (kernel.ι (Y.gaArtinSchreier p hY)) ≫
        Scheme.upperStarGaSheafToGaSheaf g :=
  kernel.lift_ι _ _ _

/-- The morphism from `g^*` of the Artin–Schreier sequence of `Y` to the Artin–Schreier sequence
of `X`: the comparison `g^* 𝔾ₐ ⟶ 𝔾ₐ` on the last two terms. -/
def artinSchreierSequenceUpperStarMap :
    (Y.artinSchreierSequence p hY).map (Etale.upperStar AddCommGrpCat.{u + 1} g) ⟶
      X.artinSchreierSequence p hX where
  τ₁ := upperStarKernelGaArtinSchreierToKernel g p hY hX
  τ₂ := Scheme.upperStarGaSheafToGaSheaf g
  τ₃ := Scheme.upperStarGaSheafToGaSheaf g
  comm₁₂ := upperStarKernelGaArtinSchreierToKernel_ι g p hY hX
  comm₂₃ := (upperStar_map_gaArtinSchreier_comp_upperStarGaSheafToGaSheaf g p hY hX).symm

/-- The inclusion `ℤ/p ⟶ 𝔾ₐ`, transposed along the constant-sheaf adjunction, sends `a` to the
image of `a` in the functions on the terminal étale `X`-scheme. -/
theorem constantSheafAdj_homEquiv_constantZModToGaSheaf_apply (a : ZMod p) :
    ULift.down (α := Γ((⊤_ X.Etale).left, ⊤))
      ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1}
        terminalIsTerminal).homEquiv _ _ (X.constantZModToGaSheaf p hX) (ULift.up a)) =
      (⊤_ X.Etale).hom.appTop (zmodRingHomOfNatCastEqZero p hX a) := by
  rw [Adjunction.homEquiv_unit]
  change ULift.down (α := Γ((⊤_ X.Etale).left, ⊤))
    ((X.constantZModToGaSheaf p hX).hom.app (op (⊤_ X.Etale))
      ((toSheafify X.smallEtaleTopology ((Functor.const _).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod p))))).app (op (⊤_ X.Etale)) (ULift.up a))) = _
  exact (congrArg (fun φ ↦ ULift.down (α := Γ((⊤_ X.Etale).left, ⊤))
    (φ.app (op (⊤_ X.Etale)) (ULift.up a))) (X.toSheafify_constantZModToGaSheaf p hX)).trans
      (X.zmodToGaPresheaf_app_apply p hX _ a)

/-- `g^*` of the inclusion `ℤ/p ⟶ 𝔾ₐ` of `Y`, followed by the comparison `g^* 𝔾ₐ ⟶ 𝔾ₐ`, is the
inclusion `ℤ/p ⟶ 𝔾ₐ` of `X` through `g^*(ℤ/p) ≅ ℤ/p`. Both transpose to ring maps
`ℤ/p → Γ(X, 𝒪)`, which agree since there is only one. -/
theorem upperStar_map_constantZModToGaSheaf_comp :
    (Etale.upperStar AddCommGrpCat.{u + 1} g).map (Y.constantZModToGaSheaf p hY) ≫
        Scheme.upperStarGaSheafToGaSheaf g =
      (Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1} g).hom.app
          (AddCommGrpCat.of (ULift.{u + 1} (ZMod p))) ≫ X.constantZModToGaSheaf p hX := by
  have hY' := ((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1}
    terminalIsTerminal).homEquiv _ _).symm_apply_apply (Y.constantZModToGaSheaf p hY)
  rw [← hY', Scheme.upperStarGaSheafToGaSheaf, upperStar_map_constantSheafAdj_homEquiv_symm_comp]
  congr 1
  apply ((constantSheafAdj X.smallEtaleTopology AddCommGrpCat.{u + 1}
    terminalIsTerminal).homEquiv _ _).injective
  rw [Equiv.apply_symm_apply]
  ext ⟨a⟩
  apply ULift.ext
  rw [constantSheafAdj_homEquiv_constantZModToGaSheaf_apply]
  change ((PreservesTerminal.iso g.Etale).inv.left).appTop
      ((pullback.fst (⊤_ Y.Etale).hom g).appTop (ULift.down (α := Γ((⊤_ Y.Etale).left, ⊤))
        ((constantSheafAdj Y.smallEtaleTopology AddCommGrpCat.{u + 1}
          terminalIsTerminal).homEquiv _ _ (Y.constantZModToGaSheaf p hY) (ULift.up a)))) = _
  rw [constantSheafAdj_homEquiv_constantZModToGaSheaf_apply p hY a]
  exact congrArg (fun φ : ZMod p →+* Γ((⊤_ X.Etale).left, ⊤) ↦ φ a)
    (Subsingleton.elim
      (((PreservesTerminal.iso g.Etale).inv.left.appTop.hom.comp
        ((pullback.fst (⊤_ Y.Etale).hom g).appTop.hom.comp
          ((⊤_ Y.Etale).hom.appTop.hom.comp (zmodRingHomOfNatCastEqZero p hY)))))
      ((⊤_ X.Etale).hom.appTop.hom.comp (zmodRingHomOfNatCastEqZero p hX)))

/-- The inclusion `ℤ/p ⟶ 𝔾ₐ` is the isomorphism `ℤ/p ≅ ker ℘` followed by `ker ℘ ⟶ 𝔾ₐ`. -/
@[reassoc]
theorem constantZModIsoKernelGaArtinSchreier_hom_comp_ι :
    (X.constantZModIsoKernelGaArtinSchreier p hX).hom ≫ kernel.ι (X.gaArtinSchreier p hX) =
      X.constantZModToGaSheaf p hX :=
  kernel.lift_ι _ _ _

/-- The isomorphisms `ℤ/p ≅ ker ℘` of `Y` and `X` are compatible with `g^*(ℤ/p) ≅ ℤ/p` and
`g^*(ker ℘_Y) ⟶ ker ℘_X`. -/
@[reassoc]
theorem upperStar_map_constantZModIsoKernel_inv_comp :
    (Etale.upperStar AddCommGrpCat.{u + 1} g).map
        (Y.constantZModIsoKernelGaArtinSchreier p hY).inv ≫
      (Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1} g).hom.app
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod p))) =
    upperStarKernelGaArtinSchreierToKernel g p hY hX ≫
      (X.constantZModIsoKernelGaArtinSchreier p hX).inv := by
  rw [Iso.eq_comp_inv]
  apply (cancel_mono (kernel.ι (X.gaArtinSchreier p hX))).1
  have hθY : (Y.constantZModIsoKernelGaArtinSchreier p hY).inv ≫
      Y.constantZModToGaSheaf p hY = kernel.ι (Y.gaArtinSchreier p hY) := by
    rw [Iso.inv_comp_eq]
    exact (constantZModIsoKernelGaArtinSchreier_hom_comp_ι p hY).symm
  rw [Category.assoc, Category.assoc, constantZModIsoKernelGaArtinSchreier_hom_comp_ι p hX,
    ← upperStar_map_constantZModToGaSheaf_comp g p hY hX,
    ← Category.assoc, ← Functor.map_comp, hθY, upperStarKernelGaArtinSchreierToKernel_ι]

/-- **Naturality of the Artin–Schreier connecting map.** The pullback `constantZModPullback p g 1`
of the image in `H¹(Y, ℤ/p)` of the connecting map of the Artin–Schreier sequence of `Y` at `s` is
the image in `H¹(X, ℤ/p)` of the connecting map of the Artin–Schreier sequence of `X` at the
pullback of `s` (`Etale.cohomologyMap g`, then the comparison `g^* 𝔾ₐ ⟶ 𝔾ₐ`). -/
theorem constantZModPullback_map_δSucc (s : Sheaf.H (Y.artinSchreierSequence p hY).X₃ 0) :
    constantZModPullback p g 1
        (Sheaf.H.map (Y.constantZModIsoKernelGaArtinSchreier p hY).inv 1
          (Sheaf.H.δSucc (Y.artinSchreierSequence_shortExact p hY) 0 s)) =
      Sheaf.H.map (X.constantZModIsoKernelGaArtinSchreier p hX).inv 1
        (Sheaf.H.δSucc (X.artinSchreierSequence_shortExact p hX) 0
          (Sheaf.H.map (artinSchreierSequenceUpperStarMap g p hY hX).τ₃ 0
            (Etale.cohomologyMap g (Y.artinSchreierSequence p hY).X₃ 0 s))) := by
  refine (congrArg (Sheaf.H.map ((Scheme.upperStarConstantSheafIso AddCommGrpCat.{u + 1} g).app
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod p)))).hom 1)
    (Etale.cohomologyMap_map g 1 _ _)).trans ?_
  refine (Sheaf.H.map_comp_apply _ _ _).symm.trans ?_
  rw [Iso.app_hom, upperStar_map_constantZModIsoKernel_inv_comp g p hY hX, Sheaf.H.map_comp_apply]
  refine congrArg (Sheaf.H.map (X.constantZModIsoKernelGaArtinSchreier p hX).inv 1) ?_
  refine (congrArg (Sheaf.H.map (artinSchreierSequenceUpperStarMap g p hY hX).τ₁ 1)
    (Etale.cohomologyMap_δSucc g (Y.artinSchreierSequence_shortExact p hY) 0 s)).trans ?_
  exact Sheaf.H.map_δSucc _ (X.artinSchreierSequence_shortExact p hX)
    (artinSchreierSequenceUpperStarMap g p hY hX) 0 _

end ArtinSchreier

section Sections

/-- The terminal object `𝟙 : X ⟶ X` of the small étale site of `X`, the object of
`AlgebraicGeometry.Scheme.isTerminalEtale`. -/
abbrev etaleTop (X : Scheme.{u}) : X.Etale :=
  MorphismProperty.Over.mk ⊤ (𝟙 X) (by infer_instance)

/-- A section `φ` of the projection `Y ×_Y X ⟶ X` (for `𝟙 : Y ⟶ Y`) pulls functions back along
the first projection as `g` does. -/
theorem appTop_appTop_pullback_fst (φ : X ⟶ pullback (𝟙 Y) g)
    (hφ : φ ≫ pullback.snd (𝟙 Y) g = 𝟙 X) (t : Γ(Y, ⊤)) :
    φ.appTop ((pullback.fst (𝟙 Y) g).appTop t) = g.appTop t := by
  have h : φ ≫ pullback.fst (𝟙 Y) g = g := by
    rw [← Category.comp_id (pullback.fst (𝟙 Y) g), pullback.condition, ← Category.assoc, hφ,
      Category.id_comp]
  have := congrArg (fun ψ ↦ ψ.appTop t) h
  simp only [Scheme.Hom.comp_appTop, CommRingCat.comp_apply] at this
  exact this

/-- On global sections, the pullback `H⁰(Y, 𝔾ₐ) → H⁰(X, 𝔾ₐ)` (`Etale.cohomologyMap g`, then the
comparison `g^* 𝔾ₐ ⟶ 𝔾ₐ`) is the pullback of functions `g.appTop : Γ(Y, 𝒪) → Γ(X, 𝒪)`. -/
theorem equiv₀_map_upperStarGaSheafToGaSheaf_cohomologyMap (x : Sheaf.H Y.gaSheaf 0) :
    ULift.down (α := Γ(X, ⊤)) (Sheaf.H.equiv₀ X.gaSheaf (Scheme.isTerminalEtale X)
        (Sheaf.H.map (Scheme.upperStarGaSheafToGaSheaf g) 0 (Etale.cohomologyMap g Y.gaSheaf 0 x))) =
      g.appTop (ULift.down (α := Γ(Y, ⊤))
        (Sheaf.H.equiv₀ Y.gaSheaf (Scheme.isTerminalEtale Y) x)) := by
  have hTY : IsTerminal (etaleTop Y) := Scheme.isTerminalEtale Y
  let e : etaleTop X ⟶ g.Etale.obj (etaleTop Y) := terminal.from _ ≫
      (PreservesTerminal.iso g.Etale).inv ≫ g.Etale.map (hTY.from _)
  refine (congrArg (ULift.down (α := Γ(X, ⊤)))
    (Etale.equiv₀_map_cohomologyMap g (Scheme.gaSheafToLowerStarGaSheaf g) x
      (Scheme.isTerminalEtale X) (Scheme.isTerminalEtale Y) e)).trans ?_
  change e.left.appTop ((pullback.fst (𝟙 Y) g).appTop _) = _
  exact appTop_appTop_pullback_fst g e.left (MorphismProperty.Over.w e) _

end Sections

end Langlands.Henniart.Laumon
