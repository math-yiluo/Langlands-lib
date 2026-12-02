/-
The proofs of `Langlands.CondensedDevissage.prop_of_subobject_filtration` and
`Langlands.CondensedDevissage.prop_of_stratification` are adapted from the proofs of the private
lemmas `filtration_mem` and `stratification_mem` in weil-conjectures
(https://github.com/formal-arithmetic-geometry/weil-conjectures) at commit
a25955cde4f85f67bef3149a6efc3efe20c22132, file
`WeilConjectures/AlgebraicGeometry/ContinuousConstructibleIntegralGluing.lean`,
Copyright (c) 2026 Bin Wu, Apache License 2.0. See licenses/WeilConjectures/LICENSE.
Modified in Langlands-lib, 1 December 2026: replace the triangulated subcategory of the derived
category by an object property of the abelian category of module objects that contains zero and is
closed under isomorphisms and extensions.
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.Extensions
public import WeilConjectures.AlgebraicGeometry.ContinuousConstructibleIntegralGluing
import all WeilConjectures.AlgebraicGeometry.ContinuousConstructibleIntegralGluing
import all WeilConjectures.AlgebraicGeometry.CondensedOpenClosedRecollement

/-! # Dévissage of condensed module objects along a stratification

Let `Λ` be a commutative condensed ring and `X` a scheme with noetherian underlying space. For a
module object `F` over `Λ_X` on the pro-étale site of `X` and a stratification `S` of `X`, a
property of module objects that contains zero and is closed under isomorphisms and extensions
holds at `F` as soon as it holds at the sheaves `(W.ι)_! k_* (k ≫ W.ι)^* F` for all opens `W` of
`X` and closed immersions `k : Z ⟶ W` whose image in `X` lies in a single stratum
(`Langlands.CondensedDevissage.prop_of_stratification_lowerStar`).

The proof filters `F` by the images of the counits `(V r).ι_! (V r).ι^* F ⟶ F` along a chain of
opens `∅ = V 0 ≤ ⋯ ≤ V m = X` whose successive differences lie in single strata
(`Topology.Stratification.exists_chain_opens`). The graded pieces are `(W.ι)_!` of the cokernels
of the counits for the inclusions `W₀ ≤ W` of successive opens; such a cokernel is supported on the
closed complement `k : Z ⟶ W` of `W₀`, hence is `k_* k^*` of itself, and its pullback to `Z` is
that of `F` (`Langlands.CondensedDevissage.exists_closedImmersion_cokernel_iso`).

The module uses private lemmas of weil-conjectures (monomorphy of the counits of extension by
zero, the supported unit and the closed restriction of the cokernel) through `import all`.
-/

@[expose] public section

universe u

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj

namespace Langlands.CondensedDevissage

open AlgebraicGeometry AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

/-- **Finite filtrations.** Let `P` be a property of objects of an abelian category that contains
the zero objects and is closed under isomorphisms and extensions. If `F` has a finite increasing
chain of subobjects from a zero subobject to `⊤` whose successive quotients satisfy `P`, then `F`
satisfies `P`. -/
theorem prop_of_subobject_filtration {C : Type*} [Category C] [Abelian C]
    (P : ObjectProperty C) [P.IsClosedUnderIsomorphisms] [P.ContainsZero]
    [P.IsClosedUnderExtensions]
    (F : C) (m : ℕ) (Fil : Fin (m + 1) → Subobject F) (hm : Monotone Fil)
    (h0 : IsZero (Subobject.underlying.obj (Fil 0))) (hlast : Fil (Fin.last m) = ⊤)
    (hgraded : ∀ (r : Fin m) (h : Fil r.castSucc ≤ Fil r.succ),
      P (cokernel (Subobject.ofLE _ _ h))) :
    P F := by
  have hFil (i : Fin (m + 1)) : P (Subobject.underlying.obj (Fil i)) := by
    induction i using Fin.induction with
    | zero => exact P.prop_of_isZero h0
    | succ i ih =>
      let f := Subobject.ofLE _ _ (hm (Fin.castSucc_le_succ i))
      let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
      have hS : S.ShortExact :=
        ShortComplex.ShortExact.mk' (ShortComplex.exact_cokernel f) inferInstance inferInstance
      exact P.prop_X₂_of_shortExact hS ih (hgraded i _)
  have htop := hFil (Fin.last m)
  rw [hlast] at htop
  exact P.prop_of_iso (asIso (⊤ : Subobject F).arrow) htop

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]

/-- **Dévissage along a stratification.** Let `X` be a scheme with noetherian underlying space,
`S` a stratification of `X` and `P` a property of module objects over `Λ_X` that contains the
zero objects and is closed under isomorphisms and extensions. If for all opens `W₀ ≤ W` of `X`
with `W \ W₀` inside one stratum `P` holds at `(W.ι)_!` of the cokernel of the counit
`ι_! ι^* (W.ι^* F) ⟶ W.ι^* F` of the inclusion `ι : W₀ ⟶ W`, then `P` holds at `F`. -/
theorem prop_of_stratification (X : Scheme.{u}) [TopologicalSpace.NoetherianSpace X]
    (P : ObjectProperty
      (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    [P.IsClosedUnderIsomorphisms] [P.ContainsZero] [P.IsClosedUnderExtensions]
    (F : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
    (S : Scheme.Stratification X)
    (hstep : ∀ (W₀ W : X.Opens) (h : W₀ ≤ W) (a : Fin S.n),
      (W : Set X) \ W₀ ⊆ S.stratum a →
      P ((W.ι)_!open⟦Λ⟧.obj (cokernel
          ((openImmersionLowerShriekUpperStarAdjunction Λ (X.homOfLE h)).counit.app
            ((W.ι)^*⟦Λ⟧.obj F))))) :
    P F := by
  obtain ⟨m, V, hV0, hVm, hstepV⟩ :=
    Topology.Stratification.exists_chain_opens S.toStratification (⊥ : X.Opens)
  let ε (W : X.Opens) :=
    (openImmersionLowerShriekUpperStarAdjunction Λ W.ι).counit.app F
  have hε (W : X.Opens) : Mono (ε W) := mono_condensed_counit Λ W.ι F
  have hfac (W₀ W : X.Opens) (h : W₀ ≤ W) :
      ∃ α : (W₀.ι)_!open⟦Λ⟧.obj ((W₀.ι)^*⟦Λ⟧.obj F) ≅
          (W.ι)_!open⟦Λ⟧.obj ((X.homOfLE h)_!open⟦Λ⟧.obj
            ((X.homOfLE h)^*⟦Λ⟧.obj ((W.ι)^*⟦Λ⟧.obj F))),
        ε W₀ = α.hom ≫ (W.ι)_!open⟦Λ⟧.map
          ((openImmersionLowerShriekUpperStarAdjunction Λ (X.homOfLE h)).counit.app
            ((W.ι)^*⟦Λ⟧.obj F)) ≫ ε W := by
    obtain ⟨α, hα⟩ := Adjunction.exists_iso_counit_app
      (openImmersionLowerShriekUpperStarAdjunction Λ W₀.ι)
      ((openImmersionLowerShriekUpperStarAdjunction Λ (X.homOfLE h)).comp
        (openImmersionLowerShriekUpperStarAdjunction Λ W.ι))
      (eqToIso (congrArg (upperStar Λ) (X.homOfLE_ι h).symm) ≪≫
        upperStarComp Λ (X.homOfLE h) W.ι) F
    exact ⟨α, hα.trans (by rw [Adjunction.comp_counit_app])⟩
  have hle (W₀ W : X.Opens) (h : W₀ ≤ W) :
      Subobject.mk (ε W₀) ≤ Subobject.mk (ε W) := by
    obtain ⟨α, hα⟩ := hfac W₀ W h
    exact Subobject.mk_le_mk_of_comm (α.hom ≫ _) (by rw [hα, Category.assoc])
  have hmono : Monotone V := Fin.monotone_iff_le_succ.mpr fun r ↦ (hstepV r).1
  apply prop_of_subobject_filtration P F m (fun r ↦ Subobject.mk (ε (V r)))
    (fun a b hab ↦ hle _ _ (hmono hab))
  · have hzero : IsZero (((Scheme.Opens.ι (V 0)))^*⟦Λ⟧.obj F) := by
      rw [hV0]
      have : IsEmpty (⊥ : X.Opens).toScheme :=
        ⟨fun x ↦ TopologicalSpace.Opens.mem_bot.mp x.2⟩
      exact module_zero_of_empty _ _
    exact (((Scheme.Opens.ι (V 0)))_!open⟦Λ⟧.map_isZero hzero).of_iso
      (Subobject.underlyingIso _)
  · have : IsIso (ε (V (Fin.last m))) := by
      change IsIso ((openImmersionLowerShriekUpperStarAdjunction Λ
        (Scheme.Opens.ι (V (Fin.last m)))).counit.app F)
      rw [hVm]
      have : IsIso (Scheme.Opens.ι (⊤ : X.Opens)) :=
        inferInstanceAs (IsIso X.topIso.hom)
      exact iso_condensed_counit Λ _ F
    exact Subobject.mk_eq_top_of_isIso _
  · intro r h
    obtain ⟨hWW, a, ha⟩ := hstepV r
    obtain ⟨α, hα⟩ := hfac _ _ hWW
    let φ := (openImmersionLowerShriekUpperStarAdjunction Λ (X.homOfLE hWW)).counit.app
      (((Scheme.Opens.ι (V r.succ)))^*⟦Λ⟧.obj F)
    let e := Subobject.cokernelOfLEMkIso _ _ α _ hα h ≪≫
      (PreservesCokernel.iso ((Scheme.Opens.ι (V r.succ)))_!open⟦Λ⟧ φ).symm
    exact P.prop_of_iso e.symm (hstep _ _ hWW a ha)

/-- **The graded pieces are closed pushforwards.** For opens `W₀ ≤ W` of a scheme `X` with
noetherian underlying space, there is a closed immersion `k : Z ⟶ W` onto the complement of `W₀`
such that the cokernel of the counit `ι_! ι^* (W.ι^* F) ⟶ W.ι^* F` of the inclusion
`ι : W₀ ⟶ W` is isomorphic to `k_* (k ≫ W.ι)^* F`. -/
theorem exists_closedImmersion_cokernel_iso (X : Scheme.{u})
    [TopologicalSpace.NoetherianSpace X]
    (F : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
    (W₀ W : X.Opens) (h : W₀ ≤ W) :
    ∃ (Z : Scheme.{u}) (k : Z ⟶ W), IsClosedImmersion k ∧
      Set.range (k ≫ W.ι) ⊆ (W : Set X) \ W₀ ∧
      Nonempty (cokernel ((openImmersionLowerShriekUpperStarAdjunction Λ
          (X.homOfLE h)).counit.app ((W.ι)^*⟦Λ⟧.obj F)) ≅
        (k)_*⟦Λ⟧.obj ((k ≫ W.ι)^*⟦Λ⟧.obj F)) := by
  have : TopologicalSpace.NoetherianSpace W₀.toScheme :=
    W₀.ι.isEmbedding.isInducing.noetherianSpace
  have : TopologicalSpace.NoetherianSpace W.toScheme :=
    W.ι.isEmbedding.isInducing.noetherianSpace
  have : QuasiCompact (X.homOfLE h) :=
    ⟨fun V _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  obtain ⟨Z, k, hk, -, hcompl, hr⟩ := closed_difference_data X W₀ W h
  have := hk
  let Q := cokernel ((openImmersionLowerShriekUpperStarAdjunction Λ
    (X.homOfLE h)).counit.app ((W.ι)^*⟦Λ⟧.obj F))
  have hu : IsIso ((upperStarLowerStarAdjunction Λ k).unit.app Q) :=
    supported_unit Λ k (X.homOfLE h) hcompl Q
      (open_cokernel_zero Λ (X.homOfLE h) ((W.ι)^*⟦Λ⟧.obj F))
  exact ⟨Z, k, hk, hr, ⟨asIso ((upperStarLowerStarAdjunction Λ k).unit.app Q) ≪≫
    (k)_*⟦Λ⟧.mapIso ((closed_cokernel_iso Λ k (X.homOfLE h) hcompl
      ((W.ι)^*⟦Λ⟧.obj F)).symm ≪≫ ((upperStarComp Λ k W.ι).app F).symm)⟩⟩

/-- **Dévissage into closed pushforwards from strata.** Let `X` be a scheme with noetherian
underlying space, `S` a stratification of `X` and `P` a property of module objects over `Λ_X`
that contains the zero objects and is closed under isomorphisms and extensions. If `P` holds at
`(W.ι)_! k_* (k ≫ W.ι)^* F` for every open `W` of `X` and every closed immersion `k : Z ⟶ W`
whose image in `X` lies in a single stratum, then `P` holds at `F`. -/
theorem prop_of_stratification_lowerStar (X : Scheme.{u})
    [TopologicalSpace.NoetherianSpace X]
    (P : ObjectProperty
      (Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)))
    [P.IsClosedUnderIsomorphisms] [P.ContainsZero] [P.IsClosedUnderExtensions]
    (F : Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X))
    (S : Scheme.Stratification X)
    (hstep : ∀ (W : X.Opens) (Z : Scheme.{u}) (k : Z ⟶ W) [IsClosedImmersion k] (a : Fin S.n),
      Set.range (k ≫ W.ι) ⊆ S.stratum a →
      P ((W.ι)_!open⟦Λ⟧.obj ((k)_*⟦Λ⟧.obj ((k ≫ W.ι)^*⟦Λ⟧.obj F)))) :
    P F := by
  refine prop_of_stratification Λ X P F S fun W₀ W h a hs ↦ ?_
  obtain ⟨Z, k, hk, hr, ⟨e⟩⟩ := exists_closedImmersion_cokernel_iso Λ X F W₀ W h
  exact P.prop_of_iso ((W.ι)_!open⟦Λ⟧.mapIso e).symm (hstep W Z k a (hr.trans hs))

end Langlands.CondensedDevissage
