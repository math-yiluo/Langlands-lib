import Langlands.Endoscopy.Weighted.FixedTorusCentralizer
import Langlands.Endoscopy.Weighted.IntegralFixedReductionProof
import Langlands.Algebra.KrekninCharZero
import Langlands.GroupScheme.Lie.AbelianLieReductiveTorus
import Langlands.GroupScheme.Lie.AffineBracketFunctoriality
import Langlands.GroupScheme.Lie.ReductiveLieAlgebraCharZero
import Langlands.GroupScheme.Dynamic.NormalSubgroupProduct
import Langlands.GroupScheme.Dynamic.ParabolicLieCriterion
import Langlands.GroupScheme.Absolute.MaximalTorusCentralizerProof
import Langlands.GroupScheme.Torus.RelativeCentralizerDescent
import Langlands.GroupScheme.Torus.RelativeFieldComparison
import Langlands.GroupScheme.Torus.CentralizerConnected
import Langlands.GroupScheme.Torus.MultiplicativeTypeCentralizerReductiveProof
import Langlands.GroupScheme.Torus.MaximalAmbient
import Langlands.GroupScheme.IdentityComponent.Transport
import Langlands.GroupScheme.ClosedSubgroupMonomorphism
import Langlands.GroupScheme.Rational.LeviFactorization
import Langlands.BruhatTits.Cartan.ActualCentralizerSplitComponent
import Langlands.Geometry.Building.TameDescent.FiniteFixedReductiveProof
import Langlands.Geometry.Building.TameDescent.CyclicFixedSmooth
import Langlands.Geometry.Building.TameDescent.FiniteFixedSmooth

/-! # Proof: the centralizer of a maximal torus of the fixed group is a maximal torus -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

namespace Langlands.Endoscopy.Weighted

open GroupScheme

set_option backward.isDefEq.respectTransparency false

namespace FixedTorusCentralizer

/-- A tangent vector of `C` lifts along an open immersion of group schemes `D ⟶ C`. -/
theorem exists_lieKernel_lift_of_isOpenImmersion {R : CommRingCat.{u}}
    {C D : GroupScheme (Spec R)} (j : D ⟶ C) [IsOpenImmersion j.hom.hom.left]
    (A : Type u) [CommRing A] [Algebra R A] (x : lieKernel C A) :
    ∃ z : lieKernel D A, Lie.targetMap j A z = x := by
  obtain ⟨z, hz, hz1⟩ := Lie.exists_dualNumberLift_of_openImmersion A j.hom.hom x.val 1 (by
    change Lie.reduction C x.val = 1 ≫ j.hom.hom
    rw [MonObj.one_comp]
    exact x.property)
  exact ⟨⟨z, hz1⟩, Subtype.ext hz⟩

set_option maxRecDepth 3000 in
/-- A tangent vector coming from a central subgroup brackets trivially with every tangent
vector. -/
theorem lie_eq_zero_of_isCentral {k : Type u} [Field k]
    {H Z : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] {z : Z ⟶ H} (hz : IsCentral z)
    (X : Additive (lieKernel H k))
    (hX : ∃ w : (algSpec (CommRingCat.of k)).obj
        (op (CommAlgCat.of (CommRingCat.of k) (DualNumber k))) ⟶ Z.X,
      w ≫ z.hom.hom = X.toMul.val)
    (Y : Additive (lieKernel H k)) : ⁅X, Y⁆ = 0 := by
  obtain ⟨w, hw⟩ := hX
  have hY : Y ∈ Lie.elementCentralizerLie H X.toMul := by
    change Y.toMul.val ∈ (Lie.elementCentralizer H X.toMul).carrier _
    intro A _ _ a
    rw [lieKernelMap_val, Lie.affineMap_apply, ← hw, ← Category.assoc]
    exact (commute_of_mem_center (hz _ _) _).symm
  let c := Lie.finiteCoordinates H
  have hzero := (Lie.mem_elementCentralizerLie_iff_adjointDifferential_self c X.toMul
    Y.toMul).mp hY
  let e := c.equiv (.of (CommRingCat.of k) k)
  have hbr : Lie.adjointDifferentialFamily c X (e Y) = e ⁅X, Y⁆ :=
    Lie.adjointDifferentialLieHom_apply_bracket c X Y
  apply e.injective
  rw [e.map_zero, ← hbr]
  exact hzero

/-- The neutral component of the fixed points of an automorphism of finite order of a
connected reductive group in characteristic zero is connected reductive. -/
theorem isConnectedReductive_of_isConnectedFixed {K : Type u} [Field K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (hG : IsConnectedReductive G)
    (α : Aut G) {m : ℕ} (hm : 0 < m) (hαm : α ^ m = 1)
    {D : GroupScheme (Spec (CommRingCat.of K))} {i : D ⟶ G} (hi : IsConnectedFixed α i) :
    IsConnectedReductive D := by
  obtain ⟨hDconn, C, f, j, hrep, hj, -⟩ := hi
  have : ConnectedSpace D.X.left := hDconn
  have : IsOpenImmersion j.hom.hom.left := hj
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : NeZero m := ⟨hm.ne'⟩
  -- The cyclic group of order `m` acting through `α`.
  let Θ : Type u := ULift.{u} (Multiplicative (ZMod m))
  let fZ : ℤ →+ Additive (Aut G) := zmultiplesHom _ (Additive.ofMul α)
  have hfZ : fZ m = 0 := by
    change ((m : ℕ) : ℤ) • Additive.ofMul α = 0
    rw [← ofMul_zpow, zpow_natCast, hαm, ofMul_one]
  let θ₀ : Multiplicative (ZMod m) →* Aut G :=
    AddMonoidHom.toMultiplicativeLeft (ZMod.lift m ⟨fZ, hfZ⟩)
  let θ : Θ →* Aut G := θ₀.comp MulEquiv.ulift.toMonoidHom
  let s : Θ := ULift.up (Multiplicative.ofAdd 1)
  have hθs : θ s = α := by
    change Additive.toMul ((ZMod.lift m ⟨fZ, hfZ⟩) 1) = α
    rw [← Int.cast_one, ZMod.lift_coe]
    change Additive.toMul ((1 : ℤ) • Additive.ofMul α) = α
    rw [one_zsmul, toMul_ofMul]
  have hs : ∀ t : Θ, t ∈ Subgroup.zpowers s := by
    intro t
    refine ⟨((Multiplicative.toAdd t.down).val : ℤ), ?_⟩
    apply MulEquiv.ulift.injective
    change (Multiplicative.ofAdd (1 : ZMod m)) ^ (((Multiplicative.toAdd t.down).val : ℤ)) =
      t.down
    rw [← ofAdd_zsmul, zsmul_one, Int.cast_natCast, ZMod.natCast_zmod_val, ofAdd_toAdd]
  have hcard : Nat.card Θ = m := by
    simp [Θ, Nat.card_eq_fintype_card, Fintype.card_multiplicative, ZMod.card]
  have hrepθ : Geometry.Building.IsFixedPointRepresentation θ f :=
    (Geometry.Building.isFixedPointRepresentation_iff_endomorphismFixed θ f hs).mpr
      (by rw [hθs]; exact hrep)
  have hcl : IsClosedSubgroup f := hrepθ.isClosedSubgroup
  obtain ⟨hCsm, hred⟩ := Geometry.Building.finiteFixedReductive K G hG Θ
    (by rw [hcard]; exact_mod_cast hm.ne') θ C f hrepθ hcl
  have : Smooth C.X.hom := hCsm
  have : IsClosedImmersion f.hom.hom.left := hcl
  have : IsAffineHom C.X.hom := by
    have h : IsAffineHom (f.hom.hom.left ≫ G.X.hom) := inferInstance
    simpa only [Over.w] using h
  obtain ⟨ψ, -⟩ := exists_iso_of_isOpenImmersion_of_connected (identityComponentι C) j
  exact hred.of_iso ψ

/-- **Fixed tangent vectors of the torus centralizer are central.** Let `c : H ⟶ G` represent
the centralizer of a maximal torus `s` of the neutral fixed group `i : D ⟶ G` of `α`, and let
`a : H ⟶ H` be the restriction of `α`. A tangent vector of `H` fixed by `a` is tangent to
the image of `S` in `H`, which is central, so it brackets trivially with every tangent
vector. -/
theorem lie_eq_zero_of_fixed {K : Type u} [Field K] [CharZero K]
    {G : GroupScheme (Spec (CommRingCat.of K))} (hG : IsConnectedReductive G)
    (α : Aut G) {m : ℕ} (hm : 0 < m) (hαm : α ^ m = 1)
    {D : GroupScheme (Spec (CommRingCat.of K))} {i : D ⟶ G} (hi : IsConnectedFixed α i)
    {S : CommGroupScheme (Spec (CommRingCat.of K))} {s : S.toGrp ⟶ D} (hs : IsMaximalTorus s)
    {H : GroupScheme (Spec (CommRingCat.of K))} {c : H ⟶ G}
    (hrep : (torusCentralizer (s ≫ i)).IsRepresentedBy c)
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom]
    {a : H ⟶ H} (ha : a ≫ c = c ≫ α.asIso.hom)
    (X : Additive (lieKernel H K)) (hX : X.toMul.val ≫ a.hom.hom = X.toMul.val)
    (Y : Additive (lieKernel H K)) : ⁅X, Y⁆ = 0 := by
  have hD := isConnectedReductive_of_isConnectedFixed hG α hm hαm hi
  obtain ⟨-, C, f, j, hrepf, hj, hjf⟩ := hi
  have : IsOpenImmersion j.hom.hom.left := hj
  have : Mono f.hom.hom := hrepf.1
  have : Mono c.hom.hom := hrep.1
  -- The image of `X` in `G` is fixed by `α`, so it comes from `C`.
  have hfixed : X.toMul.val ≫ c.hom.hom ∈
      (endomorphismFixedSubgroup α.asIso.hom).carrier _ := by
    change (X.toMul.val ≫ c.hom.hom) ≫ α.asIso.hom.hom.hom = X.toMul.val ≫ c.hom.hom
    rw [Category.assoc, ← Grp.comp_hom_hom, ← ha, Grp.comp_hom_hom, ← Category.assoc, hX]
  rw [← hrepf.2] at hfixed
  obtain ⟨y, hy⟩ := SubgroupFunctor.mem_range.mp hfixed
  have hy1 : y ∈ (Lie.reduction C (A := K)).ker := by
    apply mem_lieKernel_of_comp f y
    rw [hy]
    exact (Lie.targetMap c K X.toMul).property
  -- It lifts along the open immersion `j`, to a tangent vector of `D`.
  obtain ⟨z, hz⟩ := exists_lieKernel_lift_of_isOpenImmersion j K ⟨y, hy1⟩
  have hzi : z.val ≫ i.hom.hom = X.toMul.val ≫ c.hom.hom := by
    have hzv : z.val ≫ j.hom.hom = y := congrArg Subtype.val hz
    rw [← hjf, Grp.comp_hom_hom, ← Category.assoc, hzv, hy]
  -- It centralizes `S` in `D`, hence lies in `S`.
  have hzc : z.val ∈ (torusCentralizer s).carrier _ := by
    have hXc : X.toMul.val ≫ c.hom.hom ∈ (torusCentralizer (s ≫ i)).carrier _ := by
      rw [← hrep.2]
      exact SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩
    have : Mono i.hom.hom := by
      rw [← hjf, Grp.comp_hom_hom]
      infer_instance
    intro V b t
    have h := hXc V b t
    rw [← hzi] at h
    apply (commute_iff_eq _ _).mpr
    apply (cancel_mono i.hom.hom).mp
    rw [MonObj.mul_comp, MonObj.mul_comp]
    simpa only [Category.assoc, Grp.comp_hom_hom] using h.eq
  rw [maximalTorusCentralizer K D hD S s hs] at hzc
  obtain ⟨w, hw⟩ := SubgroupFunctor.mem_range.mp hzc
  -- The factorization of `s ≫ i` through `H` is central.
  let s' : S.toGrp ⟶ H :=
    hrep.liftOfLE (s ≫ i) (range_le_torusCentralizer (s ≫ i))
  have hs' : s' ≫ c = s ≫ i := hrep.liftOfLE_comp _ _
  have hcent : IsCentral s' := BruhatTits.Cartan.isCentral_of_torusCentralizer hrep hs'
  refine lie_eq_zero_of_isCentral hcent X ⟨w, ?_⟩ Y
  apply (cancel_mono c.hom.hom).mp
  rw [Category.assoc, ← Grp.comp_hom_hom, hs', Grp.comp_hom_hom, ← Category.assoc, hw, hzi]

/-- **A torus centralizer which is a torus is a maximal torus.** If a closed torus `c`
represents the centralizer of `t`, then every closed torus containing it is commutative and
contains the image of `t`, so it centralizes `t` and is contained in `c`. -/
theorem isMaximalTorus_of_torusCentralizer {K : Type u} [Field K]
    {G : GroupScheme (Spec (CommRingCat.of K))}
    {S T : CommGroupScheme (Spec (CommRingCat.of K))} {t : S.toGrp ⟶ G} {c : T.toGrp ⟶ G}
    (hT : IsTorus T.toGrp) (hc : IsClosedSubgroup c)
    (hrep : (torusCentralizer t).IsRepresentedBy c) : IsMaximalTorus c := by
  have : Mono c.hom.hom := hrep.1
  refine ⟨hT, hc, fun T' i' f _ hi' hf => ?_⟩
  have : Mono i'.hom.hom := hi'.mono_overHom
  let s' : S.toGrp ⟶ T.toGrp := hrep.liftOfLE t (range_le_torusCentralizer t)
  have hs' : s' ≫ c = t := hrep.liftOfLE_comp _ _
  have hle : SubgroupFunctor.range i' ≤ torusCentralizer t := by
    intro U g hg
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hg
    intro V b x
    have hx : x ≫ t.hom.hom = (x ≫ s'.hom.hom ≫ f.hom.hom) ≫ i'.hom.hom := by
      rw [← hs', ← hf]
      simp only [Grp.comp_hom_hom, Category.assoc]
    rw [hx, ← Category.assoc b]
    apply (commute_iff_eq _ _).mpr
    rw [← MonObj.mul_comp, ← MonObj.mul_comp, mul_comm]
  let g : T'.toGrp ⟶ T.toGrp := hrep.liftOfLE i' hle
  have hg : g ≫ c = i' := hrep.liftOfLE_comp _ _
  refine ⟨⟨g, ?_, ?_⟩⟩
  · apply Grp.hom_ext
    apply (cancel_mono c.hom.hom).mp
    rw [← Grp.comp_hom_hom, Category.assoc, hg, hf, Grp.id_hom_hom, Category.id_comp]
  · apply Grp.hom_ext
    apply (cancel_mono i'.hom.hom).mp
    rw [← Grp.comp_hom_hom, Category.assoc, hf, hg, Grp.id_hom_hom, Category.id_comp]

end FixedTorusCentralizer

open FixedTorusCentralizer in
/-- **The centralizer of a maximal torus of the fixed group is a maximal torus**
(Steinberg; Kottwitz–Shelstad, Theorem 1.1.A). -/
theorem fixedTorusCentralizer : FixedTorusCentralizerStatement.{u} := by
  intro K _ _ G hG α m hm hαm D i hi S s hs
  have : IsAffineHom G.X.hom := hG.isAffineHom
  have : Smooth G.X.hom := hG.smooth
  have : ConnectedSpace G.X.left := hG.connectedSpace
  -- The centralizer `H` of `S` in `G`: smooth, closed, connected and reductive.
  obtain ⟨H, c, hc, hHsm, hrep⟩ :=
    relativeTorusCentralizer_hasSmoothClosedRepresentative (s ≫ i) hs.1.isRelativeTorus
      hG.smooth
  have : Smooth H.X.hom := hHsm
  have : IsClosedImmersion c.hom.hom.left := hc
  have : IsAffineHom H.X.hom := by
    have h : IsAffineHom (c.hom.hom.left ≫ G.X.hom) := inferInstance
    simpa only [Over.w] using h
  have : Mono c.hom.hom := hrep.1
  have : ConnectedSpace H.X.left := hs.1.connectedSpace_centralizer (s ≫ i) hrep
  have hHred : IsConnectedReductive H := by
    obtain ⟨hCsm, hred⟩ := multiplicativeTypeCentralizerReductive K G hG S (s ≫ i)
      hs.1.isMultiplicativeType H c hrep hc
    exact IsConnectedReductive.of_iso (IdentityComponent.connectedIso H).symm hred
  -- `α` fixes the points of `D`.
  have hfixD : ∀ (U : Over (Spec (CommRingCat.of K))) (x : U ⟶ D.X),
      x ≫ i.hom.hom ≫ α.asIso.hom.hom.hom = x ≫ i.hom.hom := by
    obtain ⟨-, C, f, j, hrepf, -, hjf⟩ := hi
    intro U x
    have hx : x ≫ i.hom.hom ∈ (endomorphismFixedSubgroup α.asIso.hom).carrier U := by
      rw [← hrepf.2]
      exact SubgroupFunctor.mem_range.mpr
        ⟨x ≫ j.hom.hom, by rw [← hjf, Grp.comp_hom_hom, Category.assoc]⟩
    rw [← Category.assoc]
    exact hx
  -- `α` restricts to an endomorphism `a` of `H`.
  have hle : SubgroupFunctor.range (c ≫ α.asIso.hom) ≤ torusCentralizer (s ≫ i) := by
    intro U g hg
    obtain ⟨y, rfl⟩ := SubgroupFunctor.mem_range.mp hg
    have hy : y ≫ c.hom.hom ∈ (torusCentralizer (s ≫ i)).carrier U := by
      rw [← hrep.2]
      exact SubgroupFunctor.mem_range.mpr ⟨y, rfl⟩
    intro V b x
    have h := congrArg (fun z => z ≫ α.asIso.hom.hom.hom) (hy V b x).eq
    have hx := hfixD V (x ≫ s.hom.hom)
    simp only [MonObj.mul_comp, Category.assoc, Grp.comp_hom_hom] at h hx
    apply (commute_iff_eq _ _).mpr
    simp only [Grp.comp_hom_hom]
    rw [hx] at h
    exact h
  let a : H ⟶ H := hrep.liftOfLE (c ≫ α.asIso.hom) hle
  have ha : a ≫ c = c ≫ α.asIso.hom := hrep.liftOfLE_comp _ _
  have hahom : a.hom.hom ≫ c.hom.hom = c.hom.hom ≫ α.asIso.hom.hom.hom := by
    rw [← Grp.comp_hom_hom, ha, Grp.comp_hom_hom]
  -- Its differential `σ` has order dividing `m`.
  let σ := Lie.targetMapLieHom a K
  have hpow : ∀ (n : ℕ) (X : Additive (lieKernel H K)),
      ((σ.toLinearMap ^ n) X).toMul.val ≫ c.hom.hom =
        X.toMul.val ≫ c.hom.hom ≫ (α ^ n).asIso.hom.hom.hom := by
    intro n
    induction n with
    | zero =>
      intro X
      rw [pow_zero, pow_zero, Module.End.one_apply]
      change _ = _ ≫ _ ≫ (𝟙 G : G ⟶ G).hom.hom
      rw [Grp.id_hom_hom, Category.comp_id]
    | succ n ih =>
      intro X
      rw [pow_succ, Module.End.mul_apply, ih, pow_succ]
      change (X.toMul.val ≫ a.hom.hom) ≫ c.hom.hom ≫ _ =
        X.toMul.val ≫ c.hom.hom ≫ (α.asIso.hom ≫ (α ^ n).asIso.hom).hom.hom
      rw [Grp.comp_hom_hom, Category.assoc, reassoc_of% hahom]
  have hσm : σ.toLinearMap ^ m = 1 := by
    apply LinearMap.ext
    intro X
    apply Additive.toMul.injective
    apply Subtype.ext
    apply (cancel_mono c.hom.hom).mp
    rw [hpow m X, hαm]
    change X.toMul.val ≫ c.hom.hom ≫ (𝟙 G : G ⟶ G).hom.hom = X.toMul.val ≫ c.hom.hom
    rw [Grp.id_hom_hom, Category.comp_id]
  -- The fixed vectors of `σ` are central, so the reductive Lie algebra of `H` is abelian.
  have hfixLie : ∀ X : Additive (lieKernel H K), σ X = X →
      ∀ Y : Additive (lieKernel H K), ⁅X, Y⁆ = 0 :=
    fun X hX Y => lie_eq_zero_of_fixed hG α hm hαm hi hs hrep ha X
      (congrArg (fun z => z.toMul.val) hX) Y
  have := Lie.hasCentralRadical_of_isConnectedReductive H hHred
  have hab : IsLieAbelian (Additive (lieKernel H K)) :=
    Algebra.Kreknin.isLieAbelian_of_pow_eq_one σ hm hσm hfixLie
  -- Hence `H` is a torus, and it is maximal.
  have hT : IsTorus H := hHred.isTorus_of_lie_eq_zero fun X Y => hab.1 X Y
  let T : CommGroupScheme (Spec (CommRingCat.of K)) := { X := H.X, comm := hT.isCommMonObj }
  exact ⟨T, c, isMaximalTorus_of_torusCentralizer (T := T) hT hc hrep, hrep⟩

end Langlands.Endoscopy.Weighted
