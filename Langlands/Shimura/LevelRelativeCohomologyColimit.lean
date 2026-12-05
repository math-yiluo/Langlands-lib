import Langlands.Shimura.LevelRelativeCohomologyPresheaf
import Langlands.Representation.Archimedean.RelativeCohomologyRepresentation
import Langlands.Representation.Compact.CharZeroAverage

/-! # Relative cohomology of fixed vectors and of all vectors of a smooth representation

Let `σG` be a representation of a topological group `G` on `W` commuting with an action
`(σK, σL)` of a Harish-Chandra pair, and `(ξK, ξL)` an action of the pair on `E`. For a subgroup
`U` of `G`, the inclusion `W^U → W` induces `fixedLevelLeg U : H^q(𝔤, K; W^U ⊗ E) →
H^q(𝔤, K; W ⊗ E)`. This module proves that these maps intertwine translation of fixed vectors
with the action of `G` on `H^q(𝔤, K; W ⊗ E)`, that they are injective for compact open `U`
when `σG` is smooth (averaging over `U`), and that, for smooth `σG` and a finite-dimensional
Lie algebra, every class comes from `H^q(𝔤, K; W^U ⊗ E)` for all `U` inside some open
subgroup. `levelCohomologyLeg` restates these maps on the values of
`levelTensorCohomologyPresheaf`. See `LevelRelativeCohomologyColimit.md`.
-/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L V V' E : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] [AddCommGroup E] [Module ℂ E]
  (P : HarishChandraPair K L)
  {ρ : Representation ℂ K V} {π : L →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ρ' : Representation ℂ K V'} {π' : L →ₗ⁅ℂ⁆ Module.End ℂ V'}
  (ξK : Representation ℂ K E) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ E) (q : ℕ)

/-- If every value of a cocycle with coefficients in `V ⊗ E` lies in the image of `V' ⊗ E` under
an injective coefficient intertwiner `ι ⊗ 1`, its class lies in the image of the induced map on
relative cohomology. -/
theorem mk_mem_range_cohomologyMap_of_forall_mem_range (ι : coefficientIntertwiners ρ' π' ρ π)
    (hι : Function.Injective ι.1)
    (z : P.cocycles (ρ.tprod ξK) (lieTensorRepresentation π ξL) q)
    (hz : ∀ x, (z : L [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] E) x ∈ LinearMap.range (ι.1.rTensor E)) :
    (Submodule.Quotient.mk z : P.tensorCohomology ρ π ξK ξL q) ∈
      LinearMap.range (P.cohomologyMap (tensorRightCoefficientIntertwiners ξK ξL ι) q) := by
  let j := tensorRightCoefficientIntertwiners ξK ξL ι
  have hj : Function.Injective j.1 := Module.Flat.rTensor_preserves_injective_linearMap ι.1 hι
  let e := LinearEquiv.ofInjective j.1 hj
  let z' : L [⋀^Fin q]→ₗ[ℂ] V' ⊗[ℂ] E :=
    e.symm.toLinearMap.compAlternatingMap
      ((z : L [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] E).codRestrict (LinearMap.range j.1) hz)
  have hzz : j.1.compAlternatingMap z' = z := by
    ext x
    change j.1 ((LinearEquiv.ofInjective j.1 hj).symm _) = _
    rw [LinearEquiv.ofInjective_symm_apply]
    rfl
  have hz' : z' ∈ P.cochains (ρ'.tprod ξK) (lieTensorRepresentation π' ξL) q :=
    P.mem_cochains_of_compAlternatingMap j hj (by rw [hzz]; exact z.2.1)
  have hdz' : chevalleyEilenbergDifferential (lieTensorRepresentation π' ξL) q z' = 0 := by
    funext x
    apply hj
    rw [← chevalleyEilenbergDifferential_compAlternatingMap j, hzz,
      show chevalleyEilenbergDifferential _ q (z : L [⋀^Fin q]→ₗ[ℂ] V ⊗[ℂ] E) = 0 from
        LinearMap.mem_ker.mp z.2.2]
    exact (j.1.map_zero).symm
  let w : P.cocycles (ρ'.tprod ξK) (lieTensorRepresentation π' ξL) q :=
    ⟨z', hz', LinearMap.mem_ker.mpr hdz'⟩
  have hw : j.1.compAlternatingMap (w : L [⋀^Fin q]→ₗ[ℂ] V' ⊗[ℂ] E) ∈
      P.cocycles (ρ.tprod ξK) (lieTensorRepresentation π ξL) q := by
    change j.1.compAlternatingMap z' ∈ _
    rw [hzz]
    exact z.2
  refine ⟨Submodule.Quotient.mk w, ?_⟩
  rw [P.cohomologyMap_mk j q w hw]
  congr 1
  exact Subtype.ext hzz

end Langlands.Archimedean.HarishChandraPair

namespace Langlands.Shimura.LevelHecke

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe uG uK uL uW uE

variable {G : Type uG} {K : Type uK} {L : Type uL} {W : Type uW} {E : Type uE}
  [Group G] [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup W] [Module ℂ W] [AddCommGroup E] [Module ℂ E]
  {σG : Representation ℂ G W} (σK : Representation ℂ K W) (σL : L →ₗ⁅ℂ⁆ Module.End ℂ W)
  (hK : ∀ g k, σG g * σK k = σK k * σG g) (hL : ∀ g x, σG g * σL x = σL x * σG g)
  (P : HarishChandraPair K L) (ξK : Representation ℂ K E) (ξL : L →ₗ⁅ℂ⁆ Module.End ℂ E)
  (q : ℕ)

/-- The inclusion of the `U`-fixed vectors, as a coefficient intertwiner. -/
def fixedLevelInclusion (U : Subgroup G) :
    coefficientIntertwiners (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL)
      σK σL :=
  ⟨(fixedVectors σG U).subtype,
    mem_coefficientIntertwiners.mpr ⟨fun _ _ => rfl, fun _ _ => rfl⟩⟩

@[simp] theorem fixedLevelInclusion_apply (U : Subgroup G) (v : fixedVectors σG U) :
    (fixedLevelInclusion σK σL hK hL U).1 v = v.1 :=
  rfl

/-- The map `H^q(𝔤, K; W^U ⊗ E) → H^q(𝔤, K; W ⊗ E)` induced by the inclusion of the
`U`-fixed vectors. -/
abbrev fixedLevelLeg (U : Subgroup G) :
    P.tensorCohomology (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL) ξK ξL q
      →ₗ[ℂ] P.tensorCohomology σK σL ξK ξL q :=
  P.cohomologyMap (tensorRightCoefficientIntertwiners ξK ξL (fixedLevelInclusion σK σL hK hL U)) q

/-- Translating fixed vectors by `g` and then including them is including them and then acting
by `g`. -/
theorem fixedLevelLeg_comp_translate {U U' : Subgroup G} (g : G)
    (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U) :
    (fixedLevelLeg σK σL hK hL P ξK ξL q U').comp
        (fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q g hg) =
      (P.tensorCohomologyRepresentation σK σL σG hK hL ξK ξL q g).comp
        (fixedLevelLeg σK σL hK hL P ξK ξL q U) := by
  have h : coefficientIntertwinersComp
      (tensorRightCoefficientIntertwiners ξK ξL (fixedLevelTranslate σK σL hK hL g hg))
      (tensorRightCoefficientIntertwiners ξK ξL (fixedLevelInclusion σK σL hK hL U')) =
    coefficientIntertwinersComp
      (tensorRightCoefficientIntertwiners ξK ξL (fixedLevelInclusion σK σL hK hL U))
      (tensorRightCoefficientIntertwiners ξK ξL
        (commutingCoefficientIntertwiner σK σL σG hK hL g)) :=
    Subtype.ext (TensorProduct.ext' fun _ _ => rfl)
  rw [fixedLevelLeg, fixedLevelLeg, fixedLevelTranslateCohomology, ← cohomologyMap_comp, h,
    cohomologyMap_comp]
  rfl

theorem fixedLevelLeg_translate_apply {U U' : Subgroup G} (g : G)
    (hg : ∀ u ∈ U', g⁻¹ * u * g ∈ U)
    (x : P.tensorCohomology (fixedLevelGroupAction U σK hK) (fixedLevelLieAction U σL hL)
      ξK ξL q) :
    fixedLevelLeg σK σL hK hL P ξK ξL q U'
        (fixedLevelTranslateCohomology σK σL hK hL P ξK ξL q g hg x) =
      P.tensorCohomologyRepresentation σK σL σG hK hL ξK ξL q g
        (fixedLevelLeg σK σL hK hL P ξK ξL q U x) :=
  LinearMap.congr_fun (fixedLevelLeg_comp_translate σK σL hK hL P ξK ξL q g hg) x

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- Averaging over a compact open level `U`, as a coefficient intertwiner from all vectors to the
`U`-fixed vectors. -/
def fixedLevelAverage (hσ : IsSmooth σG) (U : CompactOpenLevel G) :
    coefficientIntertwiners σK σL (fixedLevelGroupAction U.subgroup σK hK)
      (fixedLevelLieAction U.subgroup σL hL) :=
  ⟨Compact.CharZero.fixedProjection σG hσ U.openSubgroup U.isCompact,
    mem_coefficientIntertwiners.mpr
      ⟨fun k v => Subtype.ext (LinearMap.congr_fun
          (Compact.CharZero.averageMap_commute σG σG hσ hσ U.openSubgroup U.isCompact
            ⟨σK k, fun g => (hK g k).symm⟩) v).symm,
        fun x v => Subtype.ext (LinearMap.congr_fun
          (Compact.CharZero.averageMap_commute σG σG hσ hσ U.openSubgroup U.isCompact
            ⟨σL x, fun g => (hL g x).symm⟩) v).symm⟩⟩

/-- For a smooth representation and a compact open level `U`, the map from the relative
cohomology of the `U`-fixed vectors is injective. -/
theorem fixedLevelLeg_injective (hσ : IsSmooth σG) (U : CompactOpenLevel G) :
    Function.Injective (fixedLevelLeg σK σL hK hL P ξK ξL q U.subgroup) := by
  have hr : (fixedLevelAverage σK σL hK hL hσ U).1.comp
      (fixedLevelInclusion σK σL hK hL U.subgroup).1 = LinearMap.id :=
    LinearMap.ext fun v =>
      Compact.CharZero.fixedProjection_fixed σG hσ U.openSubgroup U.isCompact v
  exact P.cohomologyMap_injective_of_retraction
    (tensorRightCoefficientIntertwiners ξK ξL (fixedLevelInclusion σK σL hK hL U.subgroup))
    (tensorRightCoefficientIntertwiners ξK ξL (fixedLevelAverage σK σL hK hL hσ U))
    (tensorRightCoefficientIntertwiners_retraction ξK ξL _ _ hr) q

omit [Group K] [LieRing L] [LieAlgebra ℂ L] [IsTopologicalGroup G] in
/-- Every element of `W ⊗ E` lies in `W^U ⊗ E` for every `U` inside some open subgroup. -/
theorem exists_openSubgroup_mem_range_rTensor (hσ : IsSmooth σG) (u : W ⊗[ℂ] E) :
    ∃ O : OpenSubgroup G, ∀ U : Subgroup G, U ≤ O.toSubgroup →
      u ∈ LinearMap.range ((fixedVectors σG U).subtype.rTensor E) := by
  induction u using TensorProduct.inductionOn with
  | tmul v e =>
    obtain ⟨O, hO⟩ := hσ v
    exact ⟨O, fun U hU => ⟨⟨v, fun u => hO ⟨u.1, hU u.2⟩⟩ ⊗ₜ e, rfl⟩⟩
  | add x y hx hy =>
    obtain ⟨O₁, h₁⟩ := hx
    obtain ⟨O₂, h₂⟩ := hy
    exact ⟨O₁ ⊓ O₂, fun U hU => Submodule.add_mem _
      (h₁ U fun _ hu => (OpenSubgroup.mem_inf.mp (hU hu)).1)
      (h₂ U fun _ hu => (OpenSubgroup.mem_inf.mp (hU hu)).2)⟩

omit [Group K] [LieRing L] [LieAlgebra ℂ L] [IsTopologicalGroup G] in
/-- The same for a finite set of elements of `W ⊗ E`. -/
theorem exists_openSubgroup_forall_mem_range_rTensor (hσ : IsSmooth σG)
    (S : Finset (W ⊗[ℂ] E)) :
    ∃ O : OpenSubgroup G, ∀ U : Subgroup G, U ≤ O.toSubgroup → ∀ s ∈ S,
      s ∈ LinearMap.range ((fixedVectors σG U).subtype.rTensor E) := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊤, fun _ _ s hs => absurd hs (Finset.notMem_empty s)⟩
  | insert a S _ ih =>
    obtain ⟨O₁, h₁⟩ := ih
    obtain ⟨O₂, h₂⟩ := exists_openSubgroup_mem_range_rTensor hσ a
    refine ⟨O₁ ⊓ O₂, fun U hU s hs => ?_⟩
    rcases Finset.mem_insert.mp hs with rfl | hs
    · exact h₂ U fun _ hu => (OpenSubgroup.mem_inf.mp (hU hu)).2
    · exact h₁ U (fun _ hu => (OpenSubgroup.mem_inf.mp (hU hu)).1) s hs

omit [Group K] [IsTopologicalGroup G] in
/-- All values of an alternating map on a finite-dimensional Lie algebra with values in
`W ⊗ E` lie in `W^U ⊗ E` for every `U` inside some open subgroup. -/
theorem exists_openSubgroup_alternatingMap_mem_range [Module.Finite ℂ L] (hσ : IsSmooth σG)
    {m : ℕ} (z : L [⋀^Fin m]→ₗ[ℂ] W ⊗[ℂ] E) :
    ∃ O : OpenSubgroup G, ∀ U : Subgroup G, U ≤ O.toSubgroup → ∀ x,
      z x ∈ LinearMap.range ((fixedVectors σG U).subtype.rTensor E) := by
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.mp (finite_span_range_alternatingMap z)
  obtain ⟨O, hO⟩ := exists_openSubgroup_forall_mem_range_rTensor hσ S
  refine ⟨O, fun U hU x => ?_⟩
  have hle : Submodule.span ℂ (Set.range z) ≤
      LinearMap.range ((fixedVectors σG U).subtype.rTensor E) := by
    rw [← hS]
    exact Submodule.span_le.mpr fun s hs => hO U hU s hs
  exact hle (Submodule.subset_span ⟨x, rfl⟩)

omit [IsTopologicalGroup G] in
/-- For a smooth representation and a finite-dimensional Lie algebra, every class of
`H^q(𝔤, K; W ⊗ E)` comes from `H^q(𝔤, K; W^U ⊗ E)` for every `U` inside some open subgroup. -/
theorem exists_openSubgroup_mem_range_fixedLevelLeg [Module.Finite ℂ L] (hσ : IsSmooth σG)
    (c : P.tensorCohomology σK σL ξK ξL q) :
    ∃ O : OpenSubgroup G, ∀ U : Subgroup G, U ≤ O.toSubgroup →
      c ∈ LinearMap.range (fixedLevelLeg σK σL hK hL P ξK ξL q U) := by
  obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ c
  obtain ⟨O, hO⟩ := exists_openSubgroup_alternatingMap_mem_range hσ
    (z : L [⋀^Fin q]→ₗ[ℂ] W ⊗[ℂ] E)
  exact ⟨O, fun U hU => P.mk_mem_range_cohomologyMap_of_forall_mem_range ξK ξL q
    (fixedLevelInclusion σK σL hK hL U) Subtype.val_injective z (hO U hU)⟩

/-! ### The maps out of the presheaf of fixed-vector cohomology -/

open _root_.CategoryTheory Opposite

/-- The map from the value `H^q(𝔤, K; W^U ⊗ E)` of `levelTensorCohomologyPresheaf` at `U` to
`H^q(𝔤, K; W ⊗ E)`, induced by the inclusion `W^U → W`. -/
def levelCohomologyLeg (U : CompactOpenLevel G) :
    (levelTensorCohomologyPresheaf σK σL hK hL P ξK ξL q).obj (op U) →ₗ[ℂ]
      P.tensorCohomology σK σL ξK ξL q :=
  fixedLevelLeg σK σL hK hL P ξK ξL q U.subgroup

omit [IsTopologicalGroup G] in
/-- The maps `levelCohomologyLeg` transform under an arrow `U' ⟶ U` with element `g` by the
action of `g` on `H^q(𝔤, K; W ⊗ E)`. -/
theorem levelCohomologyLeg_map {U U' : CompactOpenLevel G} (a : U' ⟶ U)
    (x : (levelTensorCohomologyPresheaf σK σL hK hL P ξK ξL q).obj (op U)) :
    levelCohomologyLeg σK σL hK hL P ξK ξL q U'
        (((levelTensorCohomologyPresheaf σK σL hK hL P ξK ξL q).map a.op).hom x) =
      P.tensorCohomologyRepresentation σK σL σG hK hL ξK ξL q a.element
        (levelCohomologyLeg σK σL hK hL P ξK ξL q U x) :=
  fixedLevelLeg_translate_apply σK σL hK hL P ξK ξL q a.element a.respects x

/-- For a smooth representation the maps `levelCohomologyLeg` are injective. -/
theorem levelCohomologyLeg_injective (hσ : IsSmooth σG) (U : CompactOpenLevel G) :
    Function.Injective (levelCohomologyLeg σK σL hK hL P ξK ξL q U) :=
  fixedLevelLeg_injective σK σL hK hL P ξK ξL q hσ U

omit [IsTopologicalGroup G] in
/-- For a smooth representation and a finite-dimensional Lie algebra, every class of
`H^q(𝔤, K; W ⊗ E)` is the image under `levelCohomologyLeg` of a class at every level inside
some open subgroup. -/
theorem exists_levelCohomologyLeg_eq [Module.Finite ℂ L] (hσ : IsSmooth σG)
    (c : P.tensorCohomology σK σL ξK ξL q) :
    ∃ O : OpenSubgroup G, ∀ U : CompactOpenLevel G, U.subgroup ≤ O.toSubgroup →
      ∃ x, levelCohomologyLeg σK σL hK hL P ξK ξL q U x = c := by
  obtain ⟨O, hO⟩ := exists_openSubgroup_mem_range_fixedLevelLeg σK σL hK hL P ξK ξL q hσ c
  exact ⟨O, fun U hU => LinearMap.mem_range.mp (hO U.subgroup hU)⟩

end Langlands.Shimura.LevelHecke
