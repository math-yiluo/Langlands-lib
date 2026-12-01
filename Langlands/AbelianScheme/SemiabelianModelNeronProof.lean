import Langlands.AbelianScheme.SemiabelianModelNeronStatement
import Langlands.AbelianScheme.NeronModelHomExtension
import Langlands.AbelianScheme.NeronTorusRank
import Langlands.AbelianScheme.KernelBaseChange
import Langlands.AbelianScheme.TateInjectiveSplitSemiabelian
import Langlands.GroupScheme.GenericKernelTorsionTriviality
import Langlands.GroupScheme.RelativeIdentityComponent.SmoothExistenceProof
import Langlands.GroupScheme.RelativeIdentityComponentFiberComparison
import Langlands.GroupScheme.RelativeIdentityComponentMap

/-! # Semiabelian reduction passes from a group model to the Néron model -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

open Langlands.GroupScheme

/-- Let `V` be a discrete valuation ring with fraction field `K` and let `G` be a smooth
commutative group scheme over `Spec V` whose generic fibre is isomorphic to an abelian variety
`B` of dimension `d`. Then `G` is smooth of relative dimension `d`. Flatness and the
irreducible generic fibre make the total space of `G` irreducible, so `G` has a single relative
dimension, and that of the generic fibre is `d`. -/
theorem smoothOfRelativeDimension_of_genericIso {V K : Type u} [CommRing V] [IsDomain V]
    [IsDiscreteValuationRing V] [Field K] [Algebra V K] [IsFractionRing V K]
    {B : AbelianScheme (Spec (CommRingCat.of K))}
    (G : CommGroupScheme (Spec (CommRingCat.of V))) [Smooth G.X.hom]
    (e : B.toCommGroupScheme ≅
      (CommGroupScheme.baseChange (NeronModelInfra.specGenericFibreInclusion V K)).obj G)
    {d : ℕ} (hB : B.HasRelativeDimension d) : SmoothOfRelativeDimension d G.X.hom := by
  let j := NeronModelInfra.specGenericFibreInclusion V K
  let F := (CommGroupScheme.baseChange j).obj G
  let eX : B.X ≅ F.X := (Grp.forget (Over (Spec (CommRingCat.of K)))).mapIso
    (CommGroupScheme.groupIso e)
  let : ConnectedSpace B.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := B.X.hom)
  let : IrreducibleSpace B.X.left :=
    Langlands.AlgebraicGeometry.irreducibleSpace_of_smooth_connected B.X.hom
  have : IsIso eX.hom.left := (Over.forget _).map_isIso eX.hom
  let : IrreducibleSpace G.X.left := by
    apply Langlands.AlgebraicGeometry.ProperOfFibres.irreducibleSpace_of_flat G.X.hom
      (eX.hom.left ≫ pullback.fst G.X.hom j)
    intro x hx
    have hmem : x ∈ Set.range (pullback.fst G.X.hom j) := by
      rw [Scheme.Pullback.range_fst, Set.mem_preimage, hx]
      exact Langlands.AlgebraicGeometry.ProperOfFibres.bot_mem_range_SpecMap_of_injective
        (algebraMap V K) (IsFractionRing.injective V K)
    obtain ⟨y, rfl⟩ := hmem
    obtain ⟨z, rfl⟩ := eX.hom.left.surjective y
    exact ⟨z, Scheme.Hom.comp_apply _ _ _⟩
  obtain ⟨m, hm⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
    _ _ G.X.hom inferInstance inferInstance
  let : SmoothOfRelativeDimension m F.X.hom :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension m) G.X.hom j hm
  let : SmoothOfRelativeDimension m B.X.hom := by
    rw [← Over.w eX.hom]
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + m) (eX.hom.left ≫ F.X.hom))
  let : SmoothOfRelativeDimension d B.X.hom := hB
  let x : B.X.left := Classical.arbitrary _
  have h := (Langlands.AlgebraicGeometry.fieldSmooth_topologicalKrullDimAt
    K B.X.left B.X.hom m x).symm.trans
    (Langlands.AlgebraicGeometry.fieldSmooth_topologicalKrullDimAt K B.X.left B.X.hom d x)
  have hm_eq : m = d := by exact_mod_cast h
  exact hm_eq ▸ hm

/-- A local ring has a prime number invertible in it: `2` or `3`, since their difference is
`1`. -/
theorem exists_prime_isUnit_natCast (V : Type u) [CommRing V] [IsLocalRing V] :
    ∃ ℓ : ℕ, ℓ.Prime ∧ IsUnit (ℓ : V) := by
  rcases IsLocalRing.isUnit_or_isUnit_one_sub_self (-((2 : ℕ) : V)) with h | h
  · exact ⟨2, Nat.prime_two, by simpa only [neg_neg] using h.neg⟩
  · refine ⟨3, Nat.prime_three, ?_⟩
    have h3 : ((3 : ℕ) : V) = 1 - -((2 : ℕ) : V) := by push_cast; ring
    rw [h3]
    exact h

/-- **Semiabelian reduction passes from a group model to the Néron model** (Bosch,
Lütkebohmert and Raynaud, *Néron models*, §7.4, Proposition 3). -/
theorem semiabelianModelNeron : SemiabelianModelNeronStatement.{u} := by
  intro V K _ _ _ _ _ _ B N G hGs hGsep hGqc hiso hG
  obtain ⟨e⟩ := hiso
  obtain ⟨JG, iG, hiG, ⟨PG⟩⟩ := hG
  let k := AlgebraicClosure (IsLocalRing.ResidueField V)
  let s := geometricSpecialPoint V
  let j := Spec.map (CommRingCat.ofHom (algebraMap V K))
  have : Smooth N.group.X.hom := N.property.smooth
  have : QuasiCompact N.group.X.hom := N.property.quasiCompact
  -- The Néron mapping property extends the generic isomorphism to `F : G ⟶ N`.
  obtain ⟨F, hF⟩ := baseChange_map_surjective_of_neronModelPropertyBundle K G.toGrp
    N.group.toGrp N.property (CommGroupScheme.groupHom (e.inv ≫ N.genericIso.hom))
  -- Over the generic point, `F` kills no nontrivial point.
  have hgen : ∀ (T : Over (Spec (CommRingCat.of K))) (a : (Over.map j).obj T ⟶ G.X),
      a ≫ F.hom.hom = 1 → a = 1 := by
    intro T a ha
    let E := CommGroupScheme.groupIso (e.symm ≪≫ N.genericIso)
    have : IsIso ((GroupScheme.baseChange j).map F).hom.hom := by
      rw [hF]
      exact inferInstanceAs (IsIso ((Grp.forget _).map E.hom))
    obtain ⟨b, rfl⟩ := (baseChangePointsEquiv j G.toGrp T).surjective a
    have hb : b ≫ ((GroupScheme.baseChange j).map F).hom.hom = 1 := by
      apply (baseChangePointsEquiv j N.group.toGrp T).injective
      rw [baseChangePointsEquiv_comp, map_one]
      exact ha
    have hb1 : b = 1 := by
      apply (cancel_mono ((GroupScheme.baseChange j).map F).hom.hom).mp
      rw [MonObj.one_comp]
      exact hb
    rw [hb1, map_one]
  -- A prime `ℓ` invertible in `V`, hence in the geometric residue field.
  obtain ⟨ℓ, hℓp, hℓV⟩ := exists_prime_isUnit_natCast V
  have : Fact ℓ.Prime := ⟨hℓp⟩
  have hℓVn : ∀ n : ℕ, IsUnit ((ℓ ^ n : ℕ) : V) := fun n => by
    rw [Nat.cast_pow]
    exact hℓV.pow n
  have hℓk : (ℓ : k) ≠ 0 := by
    have hu : IsUnit (ℓ : k) := by
      simpa using hℓV.map (algebraMap V k)
    exact hu.ne_zero
  -- Relative dimensions.
  obtain ⟨d, hB⟩ := exists_hasRelativeDimension_of_field B
  have hGd : SmoothOfRelativeDimension d G.X.hom :=
    smoothOfRelativeDimension_of_genericIso G e hB
  let Gk := (CommGroupScheme.baseChange s).obj G
  let Nk := N.geometricSpecialFibre
  have hGkd : SmoothOfRelativeDimension d Gk.X.hom :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension d) G.X.hom s hGd
  have hNkd : SmoothOfRelativeDimension d Nk.X.hom :=
    MorphismProperty.pullback_snd (P := @SmoothOfRelativeDimension d) N.group.X.hom s
      (N.smoothOfRelativeDimension hB)
  -- The identity component of the geometric special fibre of `G`.
  let iGh := (CommGroupScheme.groupHom iG).hom.hom
  have : IsOpenImmersion iGh.left := hiG.isOpenImmersion
  have : Mono iGh := Over.mono_of_mono_left _
  have hJGd : SmoothOfRelativeDimension d JG.X.hom := by
    have hw : iGh.left ≫ Gk.X.hom = JG.X.hom := Over.w iGh
    rw [← hw]
    let : SmoothOfRelativeDimension d Gk.X.hom := hGkd
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + d) (iGh.left ≫ Gk.X.hom))
  -- The identity component of the geometric special fibre of `N`.
  have : Smooth Nk.X.hom := hNkd.smooth
  obtain ⟨H, i, hi, -, hgeom⟩ :=
    RelativeIdentityComponent.smoothExistence _ Nk.toGrp inferInstance
  have : IsOpenImmersion i.hom.hom.left := hi.isOpenImmersion
  have : IsClosedImmersion i.hom.hom.left := hi.isClosedImmersion_of_field
  have : Mono i.hom.hom := Over.mono_of_mono_left _
  have : GeometricallyConnected H.X.hom := hgeom
  have hcomm : IsCommMonObj H.X := by
    apply (isCommMonObj_iff_isMulCommutative _).mpr
    intro U
    refine ⟨⟨fun x y => ?_⟩⟩
    apply (cancel_mono i.hom.hom).mp
    rw [MonObj.mul_comp, MonObj.mul_comp, mul_comm]
  let JN : CommGroupScheme (Spec (CommRingCat.of k)) := { H with comm := hcomm }
  let iN : JN ⟶ Nk := Additive.ofMul i
  have hiw : i.hom.hom.left ≫ Nk.X.hom = JN.X.hom := Over.w i.hom.hom
  have : QuasiCompact Nk.X.hom := by
    change QuasiCompact (pullback.snd N.group.X.hom s)
    infer_instance
  have : QuasiCompact JN.X.hom := by
    rw [← hiw]
    infer_instance
  have : ConnectedSpace JN.X.left :=
    GeometricallyConnected.connectedSpace_of_subsingleton (f := H.X.hom)
  have hJNd : SmoothOfRelativeDimension d JN.X.hom := by
    rw [← hiw]
    let : SmoothOfRelativeDimension d Nk.X.hom := hNkd
    simpa only [zero_add] using
      (inferInstance : SmoothOfRelativeDimension (0 + d) (i.hom.hom.left ≫ Nk.X.hom))
  -- The induced homomorphism of identity components.
  let Fk := CommGroupScheme.groupHom
    ((CommGroupScheme.baseChange s).map (Additive.ofMul F : G ⟶ N.group))
  obtain ⟨ψ, hψ⟩ := hiG.exists_comp_eq hi Fk
  let ψ' : JG ⟶ JN := Additive.ofMul ψ
  -- It kills no nontrivial `ℓ`-power torsion point, so its rational Tate map is injective.
  have hinj : Function.Injective (GroupScheme.Tate.PrimeAdic.rationalMap (Over.mk (𝟙 _)) ℓ
      (CommGroupScheme.groupHom ψ')) := by
    apply GroupScheme.Tate.PrimeAdic.rationalMap_injective_of_torsion
    intro n x hxn hxψ
    have hxψ' : x ≫ ψ.hom.hom = 1 := hxψ
    let y := x ≫ iGh
    have hy : y ^ (ℓ ^ n) = 1 := by
      change (x ≫ iGh) ^ (ℓ ^ n) = 1
      rw [← MonObj.pow_comp, hxn, MonObj.one_comp]
    have hyF : y ≫ Fk.hom.hom = 1 := by
      calc y ≫ Fk.hom.hom = x ≫ (ψ ≫ i).hom.hom := by
            rw [hψ, Grp.comp_hom_hom]
            exact Category.assoc _ _ _
        _ = 1 := by rw [Grp.comp_hom_hom, ← Category.assoc, hxψ', MonObj.one_comp]
    let z := baseChangePointsEquiv s G.toGrp (Over.mk (𝟙 _)) y
    have hz : z ^ (ℓ ^ n) = 1 := by
      change baseChangePointsEquiv s G.toGrp (Over.mk (𝟙 _)) y ^ (ℓ ^ n) = 1
      rw [← map_pow, hy, map_one]
    have hzF : z ≫ F.hom.hom = 1 := by
      change baseChangePointsEquiv s G.toGrp (Over.mk (𝟙 _)) y ≫ F.hom.hom = 1
      rw [← baseChangePointsEquiv_comp]
      exact (congrArg (baseChangePointsEquiv s N.group.toGrp (Over.mk (𝟙 _))) hyF).trans
        (map_one _)
    have hz1 : z = 1 := eq_one_of_pow_eq_one_of_comp_eq_one K G.toGrp N.group.toGrp F hgen
      (hℓVn n) z hz hzF
    have hy1 : y = 1 := by
      apply (baseChangePointsEquiv s G.toGrp (Over.mk (𝟙 _))).injective
      rw [map_one]
      exact hz1
    apply (cancel_mono iGh).mp
    rw [MonObj.one_comp]
    exact hy1
  obtain ⟨PN⟩ :=
    nonempty_splitSemiabelianPresentation_of_tateInjective ℓ hℓk hJGd PG hJNd ψ' hinj
  exact ⟨JN, iN, hi, ⟨PN⟩⟩

end Langlands.AbelianScheme
