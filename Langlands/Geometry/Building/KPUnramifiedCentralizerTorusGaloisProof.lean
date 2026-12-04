import Langlands.Geometry.Building.KPUnramifiedMoyPrasadQuotientStatements
import Langlands.Geometry.Building.KPMinimalCongruentCentralizerTorus
import Langlands.Geometry.Building.TorusFiltration.GaloisStability
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadGaloisProof
import Langlands.Geometry.Building.TorusFiltration.MoyPrasadStatements
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedMoyPrasad
import Langlands.Geometry.Building.TorusFiltration.WeaklyInducedMoyPrasadGalois
import Langlands.GroupScheme.Lie.LinearBaseChangeNaturality

/-! # The Galois-compatible torus piece of the unramified Moy–Prasad comparison -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

attribute [local instance high] GenericLie.instIsScalarTower

private theorem rationalPointsMap_comp {k : Type u} [Field k]
    {A B C : GroupScheme (Spec (CommRingCat.of k))} (f : A ⟶ B) (g : B ⟶ C) :
    rationalPoints.map (f ≫ g) = (rationalPoints.map g).comp (rationalPoints.map f) := by
  ext x
  simp only [MonoidHom.comp_apply, rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]

section LocalField

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local notation "K" => inertiaFixedField F
local notation "O" => fixedFieldIntegers F
local notation "bc" => GroupScheme.baseChange (algebraBaseMap F K)

private instance affineHomBaseChange {A : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom A.X.hom] : IsAffineHom (baseChanged F K A).X.hom := by
  change IsAffineHom (Limits.pullback.snd A.X.hom (baseMap F K))
  infer_instance

private theorem genericLieGaloisConjugate_naturality
    {A G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom A.X.hom] [IsAffineHom G.X.hom]
    (j : A ⟶ G) (σ : K ≃ₐ[F] K) (X : GenericLie O (baseChanged F K A)) :
    genericLieGaloisConjugate G σ (GenericLie.map O ((bc).map j) X) =
      GenericLie.map O ((bc).map j) (genericLieGaloisConjugate A σ X) := by
  apply (GenericLie.equiv O (baseChanged F K G)).injective
  simp only [genericLieGaloisConjugate, GenericLie.map_apply, LinearEquiv.apply_symm_apply]
  apply (Lie.kernelBaseChangeLinearEquiv F K G K).injective
  simp only [Lie.baseChangeGaloisEquiv_apply, LinearEquiv.apply_symm_apply,
    Lie.kernelBaseChangeLinearEquiv_target, lieKernelTargetLinear_map]

set_option backward.isDefEq.respectTransparency false in
set_option backward.isDefEq.respectTransparency.types false in
private theorem exists_descendedLiftCentralizer
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {P : ParahoricBuildingData G} {t : P.UnramifiedComparisonTorus} (L : t.ApartmentLift) :
    ∃ (S : CommGroupScheme (Spec (CommRingCat.of F))) (_ : IsTorus S.toGrp)
      (j : S.toGrp ⟶ G) (_ : IsClosedSubgroup j)
      (e : (torusUnramifiedBaseChange F S).toGrp ≅ L.buildingData.centralizer.Z),
      e.hom ≫ L.buildingData.centralizer.j = (bc).map j := by
  have hTK : IsAffineHom t.upstairsTorus.X.hom :=
    t.isMaximalSplitTorus.isSplitSubtorus.1.isAffineHom
  have hT : IsAffineHom t.T.X.hom := by
    obtain ⟨h1, h2, h3⟩ := fieldExtension_fpqc F K
    exact MorphismProperty.of_pullback_snd_of_descendsAlong
      (P := @IsAffineHom) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
      (f := t.T.X.hom) (g := algebraBaseMap F K) ⟨⟨h1, h2⟩, h3⟩ hTK
  obtain ⟨Z, j, hj, hjc⟩ := fieldCentralizerRepresentability F t.T G hT t.iT
  have hrep : (torusCentralizer t.upstairsInclusion).IsRepresentedBy ((bc).map j) := by
    rw [torusCentralizer_baseChange]
    exact hj.baseChange _
  let e := hrep.isoOfIsRepresentedBy L.centralizer.isRepresentedBy
  have hZK : IsTorus ((bc).obj Z) := IsTorus.of_iso e L.centralizer_isTorus
  have hZ : IsTorus Z := IsTorus.of_baseChange hZK
  let S : CommGroupScheme (Spec (CommRingCat.of F)) := { toGrp := Z, comm := hZ.isCommMonObj }
  exact ⟨S, hZ, j, hjc, e,
    hrep.isoOfIsRepresentedBy_hom_comp L.centralizer.isRepresentedBy⟩

private theorem minimalCongruentLie_map_iso
    (T U : CommGroupScheme (Spec (CommRingCat.of K))) [IsAffine T.X.left] [IsAffine U.X.left]
    (hT : IsTorus T.toGrp) (hU : IsTorus U.toGrp) (e : T.toGrp ≅ U.toGrp) (r : ℝ≥0) :
    (minimalCongruentLie F T hT r).map (GenericLie.map O e.hom) = minimalCongruentLie F U hU r := by
  apply le_antisymm (map_minimalCongruentLie_le F T hT hU (Additive.ofMul e.hom) r)
  intro X hX
  refine ⟨GenericLie.map O e.inv X,
    map_minimalCongruentLie_le F U hU hT (Additive.ofMul e.inv) r (Submodule.mem_map_of_mem hX), ?_⟩
  change GenericLie.map O e.hom (GenericLie.map O e.inv X) = X
  rw [← GenericLie.map_comp, e.inv_hom_id, GenericLie.map_id]

section DescendedTorus

variable (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left]
    [IsAffine (torusUnramifiedBaseChange F S).X.left] (hS : IsTorus S.toGrp)

local notation "T" => torusUnramifiedBaseChange F S
local notation "hT" => IsTorus.baseChange hS
local notation "Pts" => minimalCongruentPoints F T hT
local notation "LieLat" => minimalCongruentLie F T hT
local notation "PtQuot" => minimalCongruentQuotient F T hT
local notation "LieQuot" => minimalCongruentLieQuotient F T hT

private def TorusComparisonEquivariant (r s : ℝ≥0)
    (e : PtQuot r s ≃* Multiplicative (LieQuot r s)) : Prop :=
  ∀ (σ : K ≃ₐ[F] K) (g : Pts r) (X : LieLat r),
    e (QuotientGroup.mk g) = Multiplicative.ofAdd (Submodule.Quotient.mk X) →
    ∃ (hg : rationalConjugate F K S.toGrp σ g.val ∈ Pts r)
      (hX : (GenericLie.equiv O (T).toGrp).symm
        (Lie.baseChangeGaloisEquiv F K S.toGrp σ (GenericLie.equiv O (T).toGrp X.val)) ∈ LieLat r),
      e (QuotientGroup.mk ⟨_, hg⟩) = Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hX⟩)

private def HasTorusComparison (r s : ℝ≥0) : Prop :=
  ∃ e : PtQuot r s ≃* Multiplicative (LieQuot r s), TorusComparisonEquivariant S hS r s e

set_option maxHeartbeats 1600000 in
private theorem exists_equalDepthComparison
    (hShort : MinimalCongruentMoyPrasadGaloisStatement.{u}) (r : ℝ≥0) (hr : 0 < r) :
    HasTorusComparison S hS r r := by
  have hPts : Subsingleton (PtQuot r r) := by
    change Subsingleton (Pts r ⧸ (Pts r).subgroupOf (Pts r))
    rw [Subgroup.subgroupOf_self]
    exact QuotientGroup.subsingleton_quotient_top
  have hLie : Subsingleton (Multiplicative (LieQuot r r)) := by
    change Subsingleton (LieLat r ⧸ (LieLat r).comap (LieLat r).subtype)
    exact Submodule.Quotient.subsingleton_iff.mpr (Submodule.comap_subtype_self _)
  let e := MulEquiv.ofBijective (1 : PtQuot r r →* Multiplicative (LieQuot r r))
    ⟨fun _ _ _ => Subsingleton.elim _ _, fun Y => ⟨1, Subsingleton.elim _ _⟩⟩
  refine ⟨e, fun σ g X _ => ?_⟩
  let d : ℝ≥0 := r + min r 1
  have hrd : r < d := lt_add_of_pos_right _ (lt_min hr zero_lt_one)
  have hd1 : d ≤ r + 1 := add_le_add_right (min_le_right r 1) r
  have hd2 : d ≤ 2 * r := by simpa only [two_mul] using add_le_add_right (min_le_left r 1) r
  obtain ⟨c, hc⟩ := (hShort F S hS).2 r d hr hrd hd1 hd2
  obtain ⟨a, ha⟩ := QuotientGroup.mk_surjective
    (c.symm (Multiplicative.ofAdd (Submodule.Quotient.mk X)))
  have h := hc σ a X (by rw [ha, MulEquiv.apply_symm_apply])
  obtain ⟨_, hX, _⟩ := h
  exact ⟨minimalCongruentGaloisStable F S hS r σ g.val g.property, hX, Subsingleton.elim _ _⟩

private theorem exists_torusComparison
    (hShort : MinimalCongruentMoyPrasadGaloisStatement.{u}) {r s : ℝ≥0}
    (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak : IsWeaklyInducedTorus F T → HasTorusComparison S hS r s)
    (h : IsWeaklyInducedTorus F T ∨ s ≤ r + 1) : HasTorusComparison S hS r s := by
  rcases h with hw | hd
  · exact hWeak hw
  · rcases hrs.lt_or_eq with hlt | rfl
    · exact (hShort F S hS).2 r s hr hlt hd hs
    · exact exists_equalDepthComparison S hS hShort r hr

end DescendedTorus
end LocalField

private def WeaklyInducedTorusComparisonGalois : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (S : CommGroupScheme (Spec (CommRingCat.of F))) [IsAffine S.X.left]
    [IsAffine (torusUnramifiedBaseChange F S).X.left] (hS : IsTorus S.toGrp)
    (r s : ℝ≥0), 0 < r → r ≤ s → s ≤ 2 * r →
    IsWeaklyInducedTorus F (torusUnramifiedBaseChange F S) → HasTorusComparison S hS r s

private def HasEquivariantImageComparison
    {Γ H R W : Type u} [Group H] [Ring R] [AddCommGroup W] [Module R W]
    (P Q : Subgroup H) (L M : Submodule R W) (actH : Γ → H → H) (actW : Γ → W → W) : Prop :=
  ∃ φ : P →* Multiplicative (L.toAddSubgroup ⧸ M.toAddSubgroup.addSubgroupOf L.toAddSubgroup),
    Function.Surjective φ ∧ φ.ker = Q.subgroupOf P ∧
    ∀ (σ : Γ) (g : P) (X : L.toAddSubgroup),
      φ g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
      ∃ (hg : actH σ g.val ∈ P) (hX : actW σ X.val ∈ L.toAddSubgroup),
        φ ⟨_, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨_, hX⟩)

/-- Transport a point-to-Lie quotient comparison through the point map and differential.
The images at the two depths determine the kernel and the transported Lie quotient. -/
private theorem transportTorusComparison
    {Γ A H R V W : Type u} [CommGroup A] [Group H] [Ring R]
    [AddCommGroup V] [Module R V] [AddCommGroup W] [Module R W]
    {P Q : Subgroup A} {P' Q' : Subgroup H}
    {L M : Submodule R V} {L' M' : Submodule R W}
    {f : A →* H} {df : V →ₗ[R] W}
    {actA : Γ → A → A} {actH : Γ → H → H} {actV : Γ → V → V} {actW : Γ → W → W}
    (hf : Function.Injective f) (hdf : Function.Injective df)
    (hP : P.map f = P') (hQ : Q.map f = Q') (hL : L.map df = L') (hM : M.map df = M')
    (hfσ : ∀ σ a, f (actA σ a) = actH σ (f a))
    (hdfσ : ∀ σ Y, df (actV σ Y) = actW σ (df Y))
    (c : (P ⧸ Q.subgroupOf P) ≃* Multiplicative (L ⧸ M.comap L.subtype))
    (hc : ∀ (σ : Γ) (a : P) (Y : L),
      c (QuotientGroup.mk a) = Multiplicative.ofAdd (Submodule.Quotient.mk Y) →
      ∃ (ha : actA σ a.val ∈ P) (hY : actV σ Y.val ∈ L),
        c (QuotientGroup.mk ⟨_, ha⟩) =
          Multiplicative.ofAdd (Submodule.Quotient.mk ⟨_, hY⟩)) :
    HasEquivariantImageComparison P' Q' L' M' actH actW := by
  let ep := (P.equivMapOfInjective f hf).trans (MulEquiv.subgroupCongr hP)
  have hp (g : P) : (ep g : H) = f g := rfl
  have hLAdd : L.toAddSubgroup.map df.toAddMonoidHom = L'.toAddSubgroup :=
    congrArg Submodule.toAddSubgroup hL
  have hMAdd : M.toAddSubgroup.map df.toAddMonoidHom = M'.toAddSubgroup :=
    congrArg Submodule.toAddSubgroup hM
  let el := (L.toAddSubgroup.equivMapOfInjective df.toAddMonoidHom hdf).trans
    (AddEquiv.addSubgroupCongr hLAdd)
  have hl (X : L) : (el X : W) = df X := rfl
  have hLs : ((M.comap L.subtype).toAddSubgroup).map el.toAddMonoidHom =
      M'.toAddSubgroup.addSubgroupOf L'.toAddSubgroup := by
    ext X
    rw [AddSubgroup.mem_map_equiv]
    have h := hl (el.symm X)
    rw [el.apply_symm_apply] at h
    change (↑(el.symm X) : V) ∈ M.toAddSubgroup ↔ (X : W) ∈ M'.toAddSubgroup
    rw [← hMAdd, h]
    exact (AddSubgroup.mem_map_iff_mem (f := df.toAddMonoidHom) hdf).symm
  let eqLie : Multiplicative (L ⧸ M.comap L.subtype) ≃*
      Multiplicative (L'.toAddSubgroup ⧸ M'.toAddSubgroup.addSubgroupOf L'.toAddSubgroup) :=
    (QuotientAddGroup.congr _ _ el hLs).toMultiplicative
  let φ := eqLie.toMonoidHom.comp
    (c.toMonoidHom.comp ((QuotientGroup.mk' _).comp ep.symm.toMonoidHom))
  have hφ (g : P) : φ (ep g) = eqLie (c (QuotientGroup.mk g)) := by
    change eqLie (c (QuotientGroup.mk (ep.symm (ep g)))) = _
    rw [ep.symm_apply_apply]
  have hq (X : L) :
      eqLie (Multiplicative.ofAdd (Submodule.Quotient.mk (p := M.comap L.subtype) X)) =
        Multiplicative.ofAdd (QuotientAddGroup.mk (el X)) := rfl
  refine ⟨φ, eqLie.surjective.comp (c.surjective.comp
    ((QuotientGroup.mk'_surjective _).comp ep.symm.surjective)), ?_, ?_⟩
  · ext x
    obtain ⟨g, rfl⟩ := ep.surjective x
    change φ (ep g) = 1 ↔ (ep g : H) ∈ Q'
    rw [hφ, ← eqLie.map_one, eqLie.injective.eq_iff, ← c.map_one, c.injective.eq_iff,
      QuotientGroup.eq_one_iff, hp, ← hQ, Subgroup.mem_map_iff_mem hf]
    rfl
  · intro σ g X hgX
    obtain ⟨a, rfl⟩ := ep.surjective g
    obtain ⟨Y, rfl⟩ := el.surjective X
    rw [hφ, ← hq] at hgX
    obtain ⟨ha, hY, h⟩ := hc σ a Y (eqLie.injective hgX)
    let aσ : P := ⟨_, ha⟩
    let Yσ : L := ⟨_, hY⟩
    have haσ : (ep aσ : H) = actH σ (ep a).val := by
      rw [hp, hp]
      exact hfσ σ a.val
    have hYσ : (el Yσ : W) = actW σ (el Y).val := by
      rw [hl, hl]
      exact hdfσ σ Y.val
    refine ⟨haσ ▸ (ep aσ).property, hYσ ▸ (el Yσ).property, ?_⟩
    have eg : (⟨_, haσ ▸ (ep aσ).property⟩ : P') = ep aσ := Subtype.ext haσ.symm
    have eX : (⟨_, hYσ ▸ (el Yσ).property⟩ : L'.toAddSubgroup) = el Yσ :=
      Subtype.ext hYσ.symm
    rw [eg, eX, hφ, h]
    exact hq Yσ

set_option maxHeartbeats 1600000 in
private theorem unramifiedCentralizerTorusGalois_of_comparisons
    (hShort : MinimalCongruentMoyPrasadGaloisStatement.{u})
    (hWeak : WeaklyInducedTorusComparisonGalois.{u}) :
    UnramifiedCentralizerTorusGaloisStatement.{u} := by
  intro F fld val top loc G affG P t L r s hr hrs hs halt
  obtain ⟨S, hS, j, hj, e, he⟩ := @exists_descendedLiftCentralizer F fld val top loc G affG P t L
  let K := inertiaFixedField F
  let O := fixedFieldIntegers F
  let SK := torusUnramifiedBaseChange F S
  let hSK : IsTorus SK.toGrp := IsTorus.baseChange (K := K) hS
  let B := L.buildingData
  let T := B.centralizerTorus L.centralizer_isTorus
  let GK := baseChanged F K G
  let q : SK.toGrp ≅ T.toGrp := e
  let i : T.toGrp ⟶ GK := B.centralizer.j
  have : IsAffine S.X.left := SplittingAssembly.isAffine_of_isTorus S.toGrp hS
  have : IsAffine SK.X.left := SplittingAssembly.isAffine_of_isTorus SK.toGrp hSK
  have : IsAffineHom T.toGrp.X.hom := by
    have : IsAffine T.X.left := B.centralizerTorus_isAffine L.centralizer_isTorus
    infer_instance
  let jK : SK.toGrp ⟶ GK := (GroupScheme.baseChange (algebraBaseMap F K)).map j
  have he' : q.hom ≫ i = jK := he
  have hjK : IsClosedSubgroup jK := hj.baseChange _
  have : Mono jK.hom.hom := hjK.mono_overHom
  let Pt := minimalCongruentPoints F SK hSK
  let LL := minimalCongruentLie F SK hSK
  let IPt := B.torusImageWith (B.minimalCongruentTorusFiltration L.centralizer_isTorus)
  let ILL := B.minimalCongruentTorusLie L.centralizer_isTorus
  let f : rationalPoints SK.toGrp →* rationalPoints GK := rationalPoints.map jK
  let df : GenericLie O SK.toGrp →ₗ[O] GenericLie O GK := GenericLie.map O jK
  have hf : Function.Injective f := fun _ _ h => (cancel_mono jK.hom.hom).mp h
  have hdf : Function.Injective df := by
    intro X Y h
    apply (GenericLie.equiv O SK.toGrp).injective
    apply Lie.targetMapLinear_injective jK K
    simpa only [df, GenericLie.map_apply, LinearEquiv.apply_symm_apply] using
      congrArg (GenericLie.equiv O GK) h
  have hPt (d : ℝ≥0) : (Pt d).map f = IPt d := by
    change _ = (minimalCongruentPoints F T L.centralizer_isTorus d).map
      (rationalPoints.map i)
    rw [← minimalCongruentPoints_map_iso F SK T hSK L.centralizer_isTorus q d,
      Subgroup.map_map, ← rationalPointsMap_comp, he']
  have hLL (d : ℝ≥0) : (LL d).map df = ILL d := by
    change _ = (minimalCongruentLie F T L.centralizer_isTorus d).map (GenericLie.map O i)
    have hcomp : (GenericLie.map O i).comp (GenericLie.map O q.hom) = df := by
      ext X
      rw [LinearMap.comp_apply, ← GenericLie.map_comp, he']
    rw [← minimalCongruentLie_map_iso SK T hSK L.centralizer_isTorus q d,
      ← Submodule.map_comp, hcomp]
  have halt' : IsWeaklyInducedTorus F SK ∨ s ≤ r + 1 :=
    halt.imp (IsWeaklyInducedTorus.of_iso F q) id
  obtain ⟨c, hc⟩ := exists_torusComparison S hS hShort hr hrs hs
    (hWeak F S hS r s hr hrs hs) halt'
  let actS : (K ≃ₐ[F] K) → rationalPoints SK.toGrp → rationalPoints SK.toGrp :=
    fun σ a => rationalConjugate F K S.toGrp σ a
  let actG : (K ≃ₐ[F] K) → rationalPoints GK → rationalPoints GK :=
    fun σ a => rationalConjugate F K G σ a
  let actLieS : (K ≃ₐ[F] K) → GenericLie O SK.toGrp → GenericLie O SK.toGrp :=
    genericLieGaloisConjugate S.toGrp
  let actLieG : (K ≃ₐ[F] K) → GenericLie O GK → GenericLie O GK := genericLieGaloisConjugate G
  have hfσ (σ : K ≃ₐ[F] K) (a : rationalPoints SK.toGrp) : f (actS σ a) = actG σ (f a) :=
    (rationalConjugate_naturality F K j σ a).symm
  have hdfσ (σ : K ≃ₐ[F] K) (Y : GenericLie O SK.toGrp) :
      df (actLieS σ Y) = actLieG σ (df Y) :=
    (genericLieGaloisConjugate_naturality j σ Y).symm
  have hcmp : HasEquivariantImageComparison
      (Γ := K ≃ₐ[F] K) (H := rationalPoints GK) (R := O) (W := GenericLie O GK)
      (IPt r) (IPt s) (ILL r) (ILL s) actG actLieG := by
    refine transportTorusComparison
      (P := Pt r) (Q := Pt s) (P' := IPt r) (Q' := IPt s)
      (L := LL r) (M := LL s) (L' := ILL r) (M' := ILL s)
      (actA := actS) (actH := actG) (actV := actLieS) (actW := actLieG)
      hf hdf (hPt r) (hPt s) (hLL r) (hLL s) hfσ hdfσ ?_ ?_
    · exact c
    · exact hc
  -- The statement writes `F^ur` as the abbreviation `UnramifiedClosure F` and carries
  -- differently named instance proofs; the comparison is syntactic at reducible transparency.
  unfold HasEquivariantImageComparison at hcmp
  with_reducible exact hcmp

/-- **The Galois-compatible torus isomorphism for an apartment lift** (KP Proposition B.6.9,
with the torus comparisons of KP Propositions B.10.16 and B.10.17 in the Library's corrected
range `s ≤ 2r`). For an apartment lift `L` over `K = F^ur` with centralizer torus `T`, and
`0 < r ≤ s ≤ 2r` with `T` weakly induced or `s ≤ r + 1`, there is a surjective homomorphism
from `j(T(K)_r)` onto `dj(t(K)_r) / dj(t(K)_s)` with kernel `j(T(K)_s)` that commutes with
every `σ ∈ Aut(K/F)`. -/
theorem unramifiedCentralizerTorusGalois : UnramifiedCentralizerTorusGaloisStatement.{u} := by
  refine unramifiedCentralizerTorusGalois_of_comparisons minimalCongruentMoyPrasadGalois ?_
  intro F _ _ _ _ S _ _ hS r s hr hrs hs hWeak
  refine ⟨minimalCongruentMoyPrasadOfWeaklyInduced F _ _ r s hr hrs hs hWeak, ?_⟩
  have h := minimalCongruentMoyPrasadOfWeaklyInduced_galois F S hS hWeak r s hr hrs hs
  unfold TorusComparisonEquivariant
  with_reducible exact h

end Langlands.Geometry.Building
