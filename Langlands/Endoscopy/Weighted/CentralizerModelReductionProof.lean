import Langlands.Endoscopy.Weighted.CentralizerModelReduction
import Langlands.Endoscopy.Weighted.ShiftCentralizer
import Langlands.Geometry.Building.UnramifiedZeroCentralizer
import Langlands.GroupScheme.IntegralModel.ClosedImmersionCriterion
import Langlands.GroupScheme.IntegralModel.SmoothIntersection
import Langlands.GroupScheme.IntegralModel.InnerSemilinearCoefficientRecovery
import Langlands.GroupScheme.Rational.SubgroupConjugacyDescent
import Langlands.GroupScheme.ConjugacyBaseChange
import Langlands.GroupScheme.Rational.LocalFieldDensity
import Langlands.AlgebraicGeometry.PointTopology.RationalDensityExt
import Langlands.GroupScheme.Reductive.BaseChange
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Langlands.GroupScheme.RelativeLevi.ParabolicBaseChange
import Langlands.GroupScheme.RelativeLevi.ModuliFunctor
import Langlands.GroupScheme.Lie.Functoriality
import Langlands.GroupScheme.Lie.FiniteDimensional
import Langlands.GroupScheme.SubgroupBaseChange
import Langlands.GroupScheme.Rational.SplitTorus
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.ImageGenerationDominant
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Proof of the reduction of the good position of the connected centralizer -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme Langlands.AlgebraicGeometry.PointTopology

universe u v w

namespace CentralizerModelReduction

/-- Intertwined automorphisms have intertwined powers. -/
theorem aut_pow_comm {C : Type*} [Category C] {X Y : C} (e : X ⟶ Y) (a : Aut X) (b : Aut Y)
    (h : e ≫ b.asIso.hom = a.asIso.hom ≫ e) (k : ℕ) :
    e ≫ (b ^ k).asIso.hom = (a ^ k).asIso.hom ≫ e := by
  induction k with
  | zero =>
    change e ≫ 𝟙 _ = 𝟙 _ ≫ e
    rw [Category.comp_id, Category.id_comp]
  | succ k ih =>
    rw [pow_succ, pow_succ]
    change e ≫ (b.asIso ≪≫ (b ^ k).asIso).hom = (a.asIso ≪≫ (a ^ k).asIso).hom ≫ e
    rw [Iso.trans_hom, Iso.trans_hom, ← Category.assoc, h, Category.assoc, ih, Category.assoc]

/-- Rational points of a power of an automorphism. -/
theorem map_pow_apply {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    (α : Aut G) (n : ℕ) (y : rationalPoints G) :
    rationalPoints.map (α ^ n).asIso.hom y = (rationalPoints.mapEquiv α.asIso ^ n) y := by
  induction n generalizing y with
  | zero =>
    change y ≫ (𝟙 G : G ⟶ G).hom.hom = y
    rw [Grp.id_hom_hom, Category.comp_id]
  | succ n ih =>
    rw [pow_succ, pow_succ, MulAut.mul_apply, ← ih]
    change y ≫ (α.asIso.hom ≫ (α ^ n).asIso.hom).hom.hom =
      (y ≫ α.asIso.hom.hom.hom) ≫ (α ^ n).asIso.hom.hom.hom
    rw [Grp.comp_hom_hom, Category.assoc]

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

attribute [local instance] twistedLeviTopology

/-- `Ad(η)` has finite order when `η` has finite order in a realization. -/
theorem adjoint_pow_eq_one {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    [Smooth G.X.hom] [ConnectedSpace G.X.left]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    {T : TwistedLeviModel B U m} {H : Type w} [Group H] [TopologicalSpace H]
    {i : rationalPoints G →* H} {j : X → H} (P : CentralizerPoint T i j) {n : ℕ}
    (hn : j P.point ^ n = 1) : Aut.of P.adjoint ^ n = 1 := by
  have R := P.realization
  have hconj : ∀ g, i (B.ad P.point g) = j P.point * i g * (j P.point)⁻¹ := by
    intro g
    have h1 := R.right P.point g
    rw [B.right_eq_left_ad, R.left] at h1
    rw [← h1, mul_inv_cancel_right]
  have hpow : ∀ (k : ℕ) (g : rationalPoints G),
      i (((B.ad P.point : MulAut (rationalPoints G)) ^ k) g) =
        j P.point ^ k * i g * (j P.point ^ k)⁻¹ := by
    intro k
    induction k with
    | zero => intro g; simp
    | succ k ih =>
      intro g
      rw [pow_succ, MulAut.mul_apply, ih, hconj]
      group
  have hfix : ∀ y, rationalPoints.map (Aut.of P.adjoint ^ n).asIso.hom y = y := by
    intro y
    rw [map_pow_apply]
    change ((rationalPoints.mapEquiv P.adjoint : MulAut (rationalPoints G)) ^ n) y = y
    rw [P.mapEquiv_adjoint]
    apply R.embedding.injective
    rw [hpow, hn]
    simp
  have : GeometricallyReduced G.X.hom :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.geometricallyReduced_of_smooth G.X.hom
  have : IsReduced G.X.left :=
    GeometricallyReduced.isReduced_of_flat_of_isLocallyNoetherian G.X.hom
  apply Aut.ext
  apply Iso.ext
  apply Grp.hom_ext
  refine hom_ext_of_denseRationalPoints (hasDenseRationalPoints_of_localField F G) fun p => ?_
  refine (hfix p).trans ?_
  change p = p ≫ (𝟙 G : G ⟶ G).hom.hom
  rw [Grp.id_hom_hom, Category.comp_id]

/-- A model morphism extending `t ≫ j` factors through a closed model morphism extending `j`. -/
theorem exists_hom_of_isClosedImmersion {G H T : GroupScheme (Spec (CommRingCat.of F))}
    {C : LocalFieldIntegralModel F H} {M : LocalFieldIntegralModel F T}
    {N : LocalFieldIntegralModel F G} {j : H ⟶ G} (c : C.Hom N j)
    [IsClosedImmersion c.hom.hom.hom.left] (t : T ⟶ H) (φ : M.Hom N (t ≫ j)) :
    Nonempty (M.Hom C t) := by
  let b := Spec.algebraMap (↥𝒪[F]) F
  have : IsSchemeTheoreticallyDominant b := isSchemeTheoreticallyDominant_specAlgebraMap _ F
  let p := baseChangePointsEquiv b M.group T.X M.genericIso.inv.hom.hom
  let h := baseChangePointsEquiv b C.group T.X (t.hom.hom ≫ C.genericIso.inv.hom.hom)
  have : IsIso M.genericIso.inv.hom.hom.left :=
    (Over.forget _).map_isIso ((Grp.forget _).map M.genericIso.inv)
  have : IsSchemeTheoreticallyDominant p.left := by
    rw [baseChangePointsEquiv_left]
    infer_instance
  have he : p ≫ φ.hom.hom.hom = h ≫ c.hom.hom.hom := by
    rw [← baseChangePointsEquiv_comp, ← baseChangePointsEquiv_comp, ← Grp.comp_hom_hom,
      Category.assoc, ← Grp.comp_hom_hom, ← Grp.comp_hom_hom, φ.genericIso_inv_comp,
      c.genericIso_inv_comp, Category.assoc]
  obtain ⟨a, ha⟩ := exists_over_factor_of_schematic_precomp c.hom.hom.hom p φ.hom.hom.hom h he
  have : Mono c.hom.hom.hom := Over.mono_of_mono_left _
  have : IsMonHom (a ≫ c.hom.hom.hom) := by
    rw [ha]
    infer_instance
  have : IsMonHom a := IntegralModel.SchematicClosureConstruction.isMonHom_of_comp_mono a c.hom.hom.hom
  let ψhom : M.group ⟶ C.group := Grp.homMk a
  have hψc : ψhom ≫ c.hom = φ.hom := by
    apply Grp.hom_ext
    rw [Grp.comp_hom_hom]
    exact ha
  have hmono : Mono ((GroupScheme.baseChange b).map c.hom).hom.hom := by
    change Mono ((Over.pullback b).map c.hom.hom.hom)
    infer_instance
  have hbc : (GroupScheme.baseChange b).map ψhom = M.genericIso.hom ≫ t ≫ C.genericIso.inv := by
    apply Grp.hom_ext
    apply (cancel_mono ((GroupScheme.baseChange b).map c.hom).hom.hom).mp
    rw [← Grp.comp_hom_hom, ← Grp.comp_hom_hom, ← Functor.map_comp, hψc,
      (Iso.inv_comp_eq _).mp φ.genericIso_inv_comp]
    simp only [Category.assoc]
    rw [c.genericIso_inv_comp]
  exact ⟨⟨ψhom, by rw [hbc, Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]⟩⟩

/-- The exponential bound passes to closed subgroups. -/
theorem waldspurgerGroupBound_of_isClosedSubgroup {G M : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] [IsAffineHom M.X.hom]
    (e : M ⟶ G) (he : IsClosedSubgroup e) (h : WaldspurgerGroupBound F G) :
    WaldspurgerGroupBound F M := by
  intro I _ i hi
  have hcl : IsClosedSubgroup (i ≫ (GroupScheme.baseChange (toAlgebraicClosure F)).map e) := by
    have : IsClosedImmersion i.hom.hom.left := hi
    have : IsClosedImmersion
        ((GroupScheme.baseChange (toAlgebraicClosure F)).map e).hom.hom.left := IsClosedSubgroup.baseChange (toAlgebraicClosure F) he
    change IsClosedImmersion (i.hom.hom.left ≫ _)
    infer_instance
  obtain ⟨c, hc0, hord, hd, hm⟩ := h I _ hcl
  refine ⟨c, hc0, hord, lt_of_le_of_lt ?_ hd, hm⟩
  have : Mono e.hom.hom := he.mono_overHom
  have hinj : Function.Injective (Lie.targetMapLinear e F) := by
    intro x y hxy
    exact congrArg Additive.ofMul (lieKernelHom_injective e (congrArg Additive.toMul hxy))
  gcongr
  exact LinearMap.finrank_le_finrank_of_injective hinj

end CentralizerModelReduction

open CentralizerModelReduction in
/-- Proof of `CentralizerModelReductionStatement`. -/
theorem centralizerModelReduction : CentralizerModelReductionStatement.{u, v, w} := by
  intro hIF hFL hRT F _ _ _ _ G M _ X B U m T H _ _ i j P
  have : CharZero F := T.charZero
  let b := Spec.algebraMap (↥𝒪[F]) F
  have hG : IsConnectedReductive G :=
    IsConnectedReductive.of_iso T.ambient.genericIso.symm
      (T.redG.isConnectedReductive_algebraMap F)
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  -- The integral section `x` of the Levi model and its images.
  obtain ⟨sx, hsx⟩ := P.integral
  let s : T.ambient.integralSections := rationalPoints.map T.inclusion.hom sx
  have hs : T.ambient.integralPointMap s = rationalPoints.map m P.x := by
    rw [T.inclusion.integralPointMap_naturality, hsx]
  let sP : rationalPoints T.P := rationalPoints.map T.l sx
  have hsP : rationalPoints.map T.p sP = s := by
    change (sx ≫ T.l.hom.hom) ≫ T.p.hom.hom = sx ≫ T.inclusion.hom.hom.hom
    rw [← T.factor, Grp.comp_hom_hom, Category.assoc]
  -- Integral forms of `Ad(η)` on the models of `G`, `P` and `M`.
  let θ : T.ambient.group ≅ T.ambient.group := T.act.iso ≪≫ T.ambient.group.innerIso s
  let θP : T.P ≅ T.P := T.actP ≪≫ T.P.innerIso sP
  let θM : T.levi.group ≅ T.levi.group := T.actM.iso ≪≫ T.levi.group.innerIso sx
  have hθP : T.p ≫ θ.hom = θP.hom ≫ T.p := by
    simp only [θ, θP, Iso.trans_hom, Category.assoc]
    have hsP' : sP ≫ T.p.hom.hom = s := hsP
    rw [← Category.assoc, T.preservesP, Category.assoc, innerIso_hom_comp T.p sP, hsP']
  have hθM : T.l ≫ θP.hom = θM.hom ≫ T.l := by
    simp only [θP, θM, Iso.trans_hom, Category.assoc]
    rw [← Category.assoc, T.preservesM, Category.assoc, innerIso_hom_comp T.l sx]
    rfl
  let inner : T.ambient.Hom T.ambient (G.innerIso (T.ambient.integralPointMap s)).hom :=
    ⟨(T.ambient.group.innerIso s).hom, by
      rw [baseChange_innerIso_hom, innerIso_hom_comp]
      rfl⟩
  let θhom : T.ambient.Hom T.ambient P.adjoint.hom := by
    refine ⟨θ.hom, ?_⟩
    have h := (T.act.toHom.comp inner).generic_comm
    change _ = T.ambient.genericIso.hom ≫ T.δ.hom ≫ (G.innerIso (rationalPoints.map m P.x)).hom
    rw [← hs]
    exact h
  -- Generic fibres.
  let Mg : GroupScheme (Spec (CommRingCat.of F)) := T.levi.genericFibre
  let Pg : GroupScheme (Spec (CommRingCat.of F)) := (GroupScheme.baseChange b).obj T.P
  let pg : Pg ⟶ G := (GroupScheme.baseChange b).map T.p ≫ T.ambient.genericIso.hom
  let lg : Mg ⟶ Pg := (GroupScheme.baseChange b).map T.l
  let ι' : Mg ⟶ G := lg ≫ pg
  let α : Aut G := Aut.of P.adjoint
  let αP : Pg ≅ Pg := (GroupScheme.baseChange b).mapIso θP
  let αM : Aut Mg := Aut.of ((GroupScheme.baseChange b).mapIso θM)
  have hαP : pg ≫ α.asIso.hom = αP.hom ≫ pg := by
    change ((GroupScheme.baseChange b).map T.p ≫ T.ambient.genericIso.hom) ≫ P.adjoint.hom =
      (GroupScheme.baseChange b).map θP.hom ≫ (GroupScheme.baseChange b).map T.p ≫
        T.ambient.genericIso.hom
    rw [Category.assoc, ← θhom.generic_comm, ← Category.assoc, ← Functor.map_comp]
    change (GroupScheme.baseChange b).map (T.p ≫ θ.hom) ≫ _ = _
    rw [hθP, Functor.map_comp, Category.assoc]
  have hαM : lg ≫ αP.hom = αM.asIso.hom ≫ lg := by
    change (GroupScheme.baseChange b).map T.l ≫ (GroupScheme.baseChange b).map θP.hom =
      (GroupScheme.baseChange b).map θM.hom ≫ (GroupScheme.baseChange b).map T.l
    rw [← Functor.map_comp, hθM, Functor.map_comp]
  have hι : ι' ≫ α.asIso.hom = αM.asIso.hom ≫ ι' := by
    change (lg ≫ pg) ≫ α.asIso.hom = αM.asIso.hom ≫ lg ≫ pg
    rw [Category.assoc, hαP, ← Category.assoc, hαM, Category.assoc]
  have hlgC : IsClosedSubgroup lg := (T.isLevi.baseChange b).isClosedSubgroup
  have hpgC : IsClosedSubgroup pg := by
    have : IsClosedImmersion ((GroupScheme.baseChange b).map T.p).hom.hom.left :=
      (T.parabolic.isParabolicSubgroup_baseChange T.redG b).isClosedSubgroup
    have : IsClosedImmersion T.ambient.genericIso.hom.hom.hom.left :=
      IsClosedSubgroup.of_iso T.ambient.genericIso
    change IsClosedImmersion (((GroupScheme.baseChange b).map T.p).hom.hom.left ≫ _)
    infer_instance
  have hιC : IsClosedSubgroup ι' := by
    have : IsClosedImmersion lg.hom.hom.left := hlgC
    have : IsClosedImmersion pg.hom.hom.left := hpgC
    change IsClosedImmersion (lg.hom.hom.left ≫ pg.hom.hom.left)
    infer_instance
  have hιm : ι' = T.levi.genericIso.hom ≫ m := by
    change (GroupScheme.baseChange b).map T.l ≫ (GroupScheme.baseChange b).map T.p ≫
      T.ambient.genericIso.hom = _
    rw [← Category.assoc, ← Functor.map_comp, T.factor]
    exact T.inclusion.generic_comm
  -- Finite order.
  obtain ⟨n, hn0, hncop, hnj⟩ := P.finite
  have hαn : α ^ n = 1 := adjoint_pow_eq_one P hnj
  have hαMn : αM ^ n = 1 := by
    have : Mono ι'.hom.hom := hιC.mono_overHom
    have h1 := aut_pow_comm ι' αM α hι n
    rw [hαn] at h1
    apply Aut.ext
    apply Iso.ext
    apply Grp.hom_ext
    apply (cancel_mono ι'.hom.hom).mp
    rw [← Grp.comp_hom_hom, ← h1]
    change (ι' ≫ 𝟙 G).hom.hom = (𝟙 Mg ≫ ι').hom.hom
    rw [Category.comp_id, Category.id_comp]
  have hunit : IsUnit (n : F) := (Nat.cast_ne_zero.mpr hn0.ne').isUnit
  -- The reductive model of `D`.
  have hint : ∃ f : T.ambient.Hom T.ambient α.asIso.hom, IsIso f.hom :=
    ⟨θhom, inferInstanceAs (IsIso θ.hom)⟩
  have hfixD : IsConnectedFixed α P.incl :=
    ⟨inferInstance, P.fixed, P.fix, identityComponentι P.fixed, P.represents, inferInstance, rfl⟩
  obtain ⟨⟨ND, eD, hND, heD, hlevelD⟩, -⟩ :=
    hIF F G hG T.ambient T.redG T.bound α n hn0 hncop hαn hint P.D P.incl hfixD
  -- The reductive model of `DM`.
  let leviG : LocalFieldIntegralModel F Mg :=
    { group := T.levi.group, genericIso := Iso.refl _ }
  have hMg : IsConnectedReductive Mg := T.redM.isConnectedReductive_algebraMap F
  have : IsAffineHom Mg.X.hom := hMg.isAffineHom
  have : Smooth Mg.X.hom := hMg.smooth
  have hboundM : WaldspurgerGroupBound F Mg :=
    waldspurgerGroupBound_of_isClosedSubgroup ι' hιC T.bound
  have hintM : ∃ f : leviG.Hom leviG αM.asIso.hom, IsIso f.hom := by
    let fM : leviG.Hom leviG αM.asIso.hom := by
      refine ⟨θM.hom, ?_⟩
      change (GroupScheme.baseChange b).map θM.hom ≫ 𝟙 _ =
        𝟙 _ ≫ (GroupScheme.baseChange b).map θM.hom
      rw [Category.comp_id, Category.id_comp]
    exact ⟨fM, inferInstanceAs (IsIso θM.hom)⟩
  obtain ⟨HM, jM, hrepM, -, hsmM, haffM⟩ := exists_smooth_fixed αM.asIso
  let DM := identityComponent HM
  let iL : DM ⟶ Mg := identityComponentι HM ≫ jM
  have hfixM : IsConnectedFixed αM iL :=
    ⟨inferInstance, HM, jM, identityComponentι HM, hrepM, inferInstance, rfl⟩
  obtain ⟨⟨NM, eM, hNM, -, -⟩, -⟩ :=
    hIF F Mg hMg leviG T.redM hboundM αM n hn0 hncop hαMn hintM DM iL hfixM
  -- A torus of the model of `DM` with maximally split generic fibre.
  obtain ⟨Tor, tM', TN, htM', hTN, ⟨φT⟩⟩ := hRT F DM NM hNM
  -- The inclusion `DM ⟶ D`.
  have hjM : jM ≫ αM.asIso.hom = jM :=
    (range_le_endomorphismFixedSubgroup_iff _ _).mp hrepM.2.le
  have hfixι : (iL ≫ ι') ≫ α.asIso.hom = iL ≫ ι' := by
    rw [Category.assoc, hι]
    change identityComponentι HM ≫ jM ≫ αM.asIso.hom ≫ ι' = (identityComponentι HM ≫ jM) ≫ ι'
    rw [← Category.assoc jM, hjM, Category.assoc]
  let g : DM ⟶ P.fixed := SubgroupFunctor.IsRepresentedBy.factorHom P.represents (iL ≫ ι')
    ((range_le_endomorphismFixedSubgroup_iff _ _).mpr hfixι)
  let f : DM ⟶ P.D := IdentityComponent.factor P.fixed g
  have hf : f ≫ P.incl = iL ≫ ι' := by
    change f ≫ identityComponentι P.fixed ≫ P.fix = _
    rw [← Category.assoc, IdentityComponent.factor_identityComponentι,
      SubgroupFunctor.IsRepresentedBy.factorHom_comp]
  -- `DM` is a split-torus centralizer in `D`.
  have hpg : IsRelativeParabolicSubgroup pg :=
    (T.parabolic.baseChange T.redG b).comp_iso T.ambient.genericIso
  have hlg : IsRelativeLeviSubgroup lg := T.isLevi.baseChange b
  obtain ⟨A, a, ha, hcent⟩ := hFL F G hG α n hn0 hunit hαn Pg Mg pg lg hpg hlg αP αM hαP hαM
    P.D DM P.incl iL hfixD hfixM f hf
  have hD : IsConnectedReductive P.D :=
    IsConnectedReductive.of_iso ND.genericIso.symm (hND.isConnectedReductive_algebraMap F)
  have hDM : IsConnectedReductive DM :=
    IsConnectedReductive.of_iso NM.genericIso.symm (hNM.isConnectedReductive_algebraMap F)
  have hmax := Langlands.Geometry.Building.isMaximallySplitMaximalTorus_comp_centralizer
    ha hcent hD hDM htM'
  -- The torus model maps to the model of `D`.
  let inclG : leviG.Hom T.ambient ι' := by
    refine ⟨T.l ≫ T.p, ?_⟩
    change (GroupScheme.baseChange b).map (T.l ≫ T.p) ≫ T.ambient.genericIso.hom =
      𝟙 _ ≫ ((GroupScheme.baseChange b).map T.l ≫ (GroupScheme.baseChange b).map T.p ≫
        T.ambient.genericIso.hom)
    rw [Functor.map_comp, Category.id_comp, Category.assoc]
  let φ0 := φT.comp (eM.comp inclG)
  have heq : tM' ≫ iL ≫ ι' = (tM' ≫ f) ≫ P.incl := by
    rw [Category.assoc tM' f P.incl, hf]
  have : IsClosedImmersion eD.hom.hom.hom.left := heD
  obtain ⟨ψ⟩ := exists_hom_of_isClosedImmersion eD (tM' ≫ f)
    ⟨φ0.hom, by rw [← heq]; exact φ0.generic_comm⟩
  exact ⟨{ torus := Tor
           t := tM' ≫ f
           maximal := hmax
           tM := tM' ≫ iL ≫ T.levi.genericIso.hom
           inLevi := by
             rw [Category.assoc, hf, hιm]
             simp only [Category.assoc]
           model := ND
           reductive := hND
           level := by
             change _ = IntegralModel.integralPoints ND
             rw [hlevelD, T.level]
           torusModel := TN
           torusReductive := hTN
           torusIntegral := ψ }⟩

end Langlands.Endoscopy.Weighted
