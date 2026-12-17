import Langlands.Endoscopy.LocalDuality.CocenterClasses
import Langlands.GroupScheme.Derived.CocenterQuotientProof
import Langlands.GroupScheme.Derived.SplitTorusTransport
import Langlands.GroupScheme.FppfQuotientComparison
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCocharacters

/-! # The fundamental group and torsion coinvariants of a cocenter -/

namespace Langlands.Endoscopy.LocalDuality

open _root_.CategoryTheory _root_.CategoryTheory.Limits _root_.AlgebraicGeometry GroupScheme
open GroupScheme.AlgebraicFundamentalGroup Representation

universe u v w

set_option backward.isDefEq.respectTransparency false

private theorem torsionMap_leftInverse {Γ : Type u} [Group Γ]
    {M : Type v} [AddCommGroup M] {N : Type w} [AddCommGroup N]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (f : IntertwiningMap ρ τ) (g : IntertwiningMap τ ρ) (h : Function.LeftInverse g f) :
    Function.LeftInverse (torsionMap g) (torsionMap f) := by
  have h' : Function.LeftInverse (Coinvariants.map τ ρ g) (Coinvariants.map ρ τ f) := by
    intro x
    obtain ⟨y, rfl⟩ := Coinvariants.mk_surjective ρ x
    rw [Coinvariants.map_mk, Coinvariants.map_mk, h y]
  intro x
  apply Multiplicative.toAdd.injective
  apply Subtype.ext
  exact h' x.toAdd.val

private theorem torsionMap_bijective {Γ : Type u} [Group Γ]
    {M : Type v} [AddCommGroup M] {N : Type w} [AddCommGroup N]
    {ρ : Representation ℤ Γ M} {τ : Representation ℤ Γ N}
    (f : IntertwiningMap ρ τ) (hf : Function.Bijective f) :
    Function.Bijective (torsionMap f) := by
  let e := f.ofBijective hf
  let g := e.symm.toIntertwiningMap
  exact ⟨(torsionMap_leftInverse f g e.toLinearEquiv.left_inv).injective,
    (torsionMap_leftInverse g f e.toLinearEquiv.right_inv).surjective⟩

variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {H D : GroupScheme (Spec (CommRingCat.of F))}
  {d : D ⟶ H} {T : CommGroupScheme (Spec (CommRingCat.of F))} {q : H ⟶ T.toGrp}

/-- A cocharacter killed by the cocenter map comes from the preimage torus
in the simply connected cover of the derived group. -/
private theorem cocenter_mem_corootImage (a : Choice F H) (hd : IsDerivedSubgroup d)
    (hD : IsSimplyConnected D) (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q)
    (ν : a.lattice K)
    (hν : ν ≫ (CommGroupScheme.baseChange (algebraBaseMap F K)).map
      (Additive.ofMul (a.inclusion ≫ q) : a.torus ⟶ T) = 0) :
    ν ∈ a.corootImage K := by
  have hd' := a.isCover.isDerivedSubgroup
  have hc := a.isCover.isSimplyConnectedCover
  have : IsIso a.covering := (hD.of_iso (hd'.iso hd)).central_isogeny_isIso _ _
    hc.isSimplyConnected.isSemisimple hc.isCentralIsogeny
  let j := a.covering ≫ a.derivedInclusion
  have hj : IsClosedSubgroup j := hd'.1.iso_comp (asIso a.covering)
  have hk : SubgroupFunctor.range (GroupScheme.kernelι q) = SubgroupFunctor.range j := by
    rw [hq.2.2.2, hd.2, ← hd'.2]
    exact (SubgroupFunctor.range_iso_comp (asIso a.covering) a.derivedInclusion).symm
  let f : a.torus ⟶ T := Additive.ofMul (a.inclusion ≫ q)
  let e : CommGroupScheme.kernel f ≅ a.scTorus := CommGroupScheme.isoOfGroupIso
    (kernelCompositeIntersectionIso a.inclusion j q hj hk ≪≫ pullbackSymmetry a.inclusion j)
  have he : e.hom ≫ a.scToTorus = CommGroupScheme.kernelι f := by
    apply Additive.toMul.injective
    change ((kernelCompositeIntersectionIso a.inclusion j q hj hk).hom ≫
      (pullbackSymmetry a.inclusion j).hom) ≫ pullback.snd j a.inclusion =
        GroupScheme.kernelι (a.inclusion ≫ q)
    rw [Category.assoc, pullbackSymmetry_hom_comp_snd]
    exact kernelCompositeIntersectionIso_hom_comp _ _ _ _ _
  let b := algebraBaseMap F K
  let B := CommGroupScheme.baseChange b
  let c := CommGroupScheme.kernelBaseChangeIso b f
  let l := CommGroupScheme.kernelLift (B.map f) ν hν
  refine ⟨l ≫ c.inv ≫ B.map e.hom, ?_⟩
  change (l ≫ c.inv ≫ B.map e.hom) ≫ B.map a.scToTorus = ν
  rw [Category.assoc, Category.assoc, ← B.map_comp, he,
    ← CommGroupScheme.kernelBaseChangeIso_hom_ι b f, Iso.inv_hom_id_assoc]
  exact CommGroupScheme.kernelLift_ι _ _ _

/-- Transfer integral surjectivity along the unique comparison of the
supplied quotient and the quotient from cocenter existence. -/
private theorem cocenter_surjective [IsSepClosure F K] (a : Choice F H)
    (hH : IsConnectedReductive H) (hd : IsDerivedSubgroup d) (hT : IsTorus T.toGrp)
    (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range d) q) :
    Function.Surjective (fun ν : a.lattice K => ν ≫
      (CommGroupScheme.baseChange (algebraBaseMap F K)).map
        (Additive.ofMul (a.inclusion ≫ q) : a.torus ⟶ T)) := by
  obtain ⟨Q, r, hQ, hr, _, hlift⟩ := cocenterQuotientExistence F H D d hH hd
  have surj := (hlift a.torus a.inclusion a.isMaximal K
    (isSplitTorus_baseChange_of_isSepClosure (E := K) a.torus a.isMaximal.1)).2
  let : IsAffineHom H.X.hom := hH.isAffineHom
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  let : IsAffine Q.X.left := hQ
  let : IsAffine T.X.left := SplittingAssembly.isAffine_of_isTorus T.toGrp hT
  let : QuasiCompact q.hom.hom.left := inferInstance
  let : QuasiCompact r.hom.hom.left := inferInstance
  let e : Q ≅ T := CommGroupScheme.isoOfGroupIso (FppfQuotientComparison.iso hr hq)
  let f : a.torus ⟶ Q := Additive.ofMul (a.inclusion ≫ r)
  have he : f ≫ e.hom = (Additive.ofMul (a.inclusion ≫ q) : a.torus ⟶ T) := by
    apply Additive.toMul.injective
    change (a.inclusion ≫ r) ≫ (FppfQuotientComparison.iso hr hq).hom = a.inclusion ≫ q
    rw [Category.assoc, FppfQuotientComparison.iso_fac]
  let B := CommGroupScheme.baseChange (algebraBaseMap F K)
  intro μ
  obtain ⟨ν, hν⟩ := surj (μ ≫ B.map e.inv)
  change ν ≫ B.map f = μ ≫ B.map e.inv at hν
  refine ⟨ν, ?_⟩
  change ν ≫ B.map (Additive.ofMul (a.inclusion ≫ q) : a.torus ⟶ T) = μ
  rw [← he, B.map_comp, ← Category.assoc, hν, Category.assoc, ← B.map_comp,
    e.inv_hom_id, B.map_id, Category.comp_id]

/-- For a torus quotient by a simply connected derived group, the map of
algebraic fundamental groups and its map on torsion coinvariants are bijective. -/
theorem cocenterClasses : CocenterClassesStatement.{u} := by
  intro htor F K _ _ _ _ H D hH d hd hD T hT q hq
  let hR := hT.isConnectedReductive_of_fieldSplitting
  let a := chosenChoice F H hH
  let m := fundamentalGroupMap F K H T.toGrp hH hR q
  let f : a.torus ⟶ T := Additive.ofMul (a.inclusion ≫ q)
  let e := (CommGroupScheme.baseChange (algebraBaseMap F K)).map f
  have hfac : a.IsTorusFactorization K (wholeTorusChoice F T hT) q e := by
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    change B.map a.inclusion ≫ B.map q = B.map (a.inclusion ≫ q) ≫ B.map (𝟙 T.toGrp)
    rw [B.map_id, Category.comp_id, B.map_comp]
  have hmap : ∀ ν : a.lattice K,
      m (a.projection K ν) = torusToFundamental F K T hT (ν ≫ e) :=
    (algebraicFundamentalGroupMap F K H T.toGrp hH hR a (chosenChoice F T.toGrp hR)
      q).2.1.2 (wholeTorusChoice F T hT) e hfac
  have ht := (htor F K T hT).1
  have hm : Function.Bijective m := by
    constructor
    · rw [← LinearMap.ker_eq_bot, eq_bot_iff]
      intro x hx
      obtain ⟨ν, rfl⟩ := (a.corootImage K).mkQ_surjective x
      have hν : ν ≫ e = 0 := ht.1 <| (hmap ν).symm.trans <|
        (LinearMap.mem_ker.mp hx).trans (map_zero _).symm
      exact (Submodule.Quotient.mk_eq_zero _).mpr (cocenter_mem_corootImage K a hd hD hq ν hν)
    · intro y
      obtain ⟨μ, rfl⟩ := ht.2 y
      obtain ⟨ν, rfl⟩ := cocenter_surjective K a hH hd hT hq μ
      exact ⟨_, hmap ν⟩
  exact ⟨hm, torsionMap_bijective _ hm⟩

end Langlands.Endoscopy.LocalDuality
