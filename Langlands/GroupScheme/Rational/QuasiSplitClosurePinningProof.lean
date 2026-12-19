import Langlands.GroupScheme.Rational.QuasiSplitClosurePinning
import Langlands.GroupScheme.Lie.BaseChangeFixedBasis
import Langlands.GroupScheme.Reductive.StarActionFiniteStageTower
import Langlands.GroupScheme.Reductive.RootDatumExistence
import Langlands.GroupScheme.Absolute.ParabolicDynamicProof

/-! # Galois-compatible pinnings of quasi-split groups over an algebraic closure

This module proves `QuasiSplitClosurePinningStatement`. The construction is that of
`IsQuasiSplit.exists_galoisCompatiblePinningData` (module
`Langlands.GroupScheme.Rational.QuasiSplitCompatiblePinning`), with the one step that used the
finiteness of the extension, the choice of Galois-fixed vectors on the simple root lines,
replaced by `Lie.exists_ne_zero_baseChangeGaloisEquiv_eq_of_finrank_eq_one`, which holds for
every field extension when the group is locally of finite type. -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false

namespace Langlands.GroupScheme

/-- An equivariant choice of vectors, given for each point a vector fixed by its stabilizer. -/
private theorem equivariant_choice_of_stabilizer_fixed
    {Γ : Type u} [Group Γ] {I : Type u} [MulAction Γ I]
    {V : Type u} [MulAction Γ V] (P : I → V → Prop)
    (hP : ∀ (g : Γ) (i : I) (x : V), P i x → P (g • i) (g • x))
    (hfixed : ∀ i : I, ∃ x : V, P i x ∧
      ∀ g : Γ, g • i = i → g • x = x) :
    ∃ f : I → V, (∀ i, P i (f i)) ∧
      ∀ (g : Γ) (i : I), g • f i = f (g • i) := by
  classical
  let Q := MulAction.orbitRel.Quotient Γ I
  let q : I → Q := Quotient.mk''
  let b : Q → V := fun o => (hfixed o.out).choose
  have hb (o : Q) : P o.out (b o) ∧
      ∀ g : Γ, g • o.out = o.out → g • b o = b o :=
    (hfixed o.out).choose_spec
  have ht (i : I) : ∃ g : Γ, g • (q i).out = i := by
    have h : (q i).out ∈ MulAction.orbit Γ i :=
      Quotient.exact (Quotient.out_eq' (q i))
    exact MulAction.mem_orbit_symm.mp h
  let t : I → Γ := fun i => (ht i).choose
  have hti (i : I) : t i • (q i).out = i := (ht i).choose_spec
  refine ⟨fun i => t i • b (q i), ?_, ?_⟩
  · intro i
    simpa only [hti] using hP (t i) (q i).out (b (q i)) (hb (q i)).1
  · intro g i
    have hq : q (g • i) = q i := MulAction.orbitRel.Quotient.quotient_smul_eq
    have hs : ((t (g • i))⁻¹ * g * t i) • (q i).out = (q i).out := by
      rw [mul_smul, mul_smul, hti]
      have hh := hti (g • i)
      rw [hq] at hh
      exact inv_smul_eq_iff.mpr hh.symm
    have hx := (hb (q i)).2 ((t (g • i))⁻¹ * g * t i) hs
    have he := congrArg (fun z : V => t (g • i) • z) hx
    simpa only [hq, mul_smul, smul_inv_smul] using he

/-- The coordinate of a line sending `1` to a chosen nonzero vector. -/
private def lineCoordinate {L : Type u} [Field L] {V : Type u}
    [AddCommGroup V] [Module L V] (e : L ≃ₗ[L] V) (v : V) (hv : v ≠ 0) :
    L ≃ₗ[L] V := by
  have hd : Module.finrank L V = 1 := by simpa using e.finrank_eq.symm
  let l : L →ₗ[L] V := (LinearMap.id : L →ₗ[L] L).smulRight v
  exact LinearEquiv.ofBijective l
    ⟨fun _ _ h => smul_left_injective L hv h,
      fun y => exists_smul_eq_of_finrank_eq_one hd hv y⟩

namespace SplitPinning

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local notation "b" => algebraBaseMap k K
local notation "G_K" => CategoryTheory.Functor.obj
  (GroupScheme.baseChange (algebraBaseMap k K)) G

local instance instIsAffineHomBaseChange_closurePinning : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom b)
  infer_instance

variable (p : SplitPinning ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (j : T.toGrp ⟶ G)
    (eT : p.torus ≅ ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
    (hT : p.inclusion = CommGroupScheme.groupHom eT.hom ≫
      (GroupScheme.baseChange (algebraBaseMap k K)).map j)
    (ρ : (K ≃ₐ[k] K) →* Equiv.Perm p.base.support)
    (hroot : ∀ (σ : K ≃ₐ[k] K) (a : p.base.support),
      characterLattice.congr eT (p.rootDatum.root (ρ σ a)) =
        characterLattice.galoisRepresentation k K T σ
          (characterLattice.congr eT (p.rootDatum.root a)))

include hT in
private theorem weightSpace_eq_descended (χ : characterLattice p.torus) :
    weightSpace p.inclusion χ =
      weightSpace ((GroupScheme.baseChange b).map j) (characterLattice.congr eT χ) := by
  have hid : Lie.targetMapLinear (𝟙 G_K) (CommRingCat.of K) = LinearMap.id := by
    apply LinearMap.ext
    intro x
    apply Additive.toMul.injective
    apply Subtype.ext
    simp only [lieKernelHomLinear_val, Grp.id_hom_hom, Category.comp_id]
    rfl
  have h := weightSpace_map_of_transport eT (CategoryTheory.Iso.refl G_K)
    (by simpa only [CategoryTheory.Iso.refl_hom, Category.comp_id] using hT) χ
  simpa only [CategoryTheory.Iso.refl_hom, hid, Submodule.map_id] using h

include hT hroot in
private theorem galois_mem_simpleWeightSpace (σ : K ≃ₐ[k] K) (a : p.base.support)
    {x : Additive (lieKernel G_K (CommRingCat.of K))}
    (hx : x ∈ weightSpace p.inclusion (p.rootDatum.root a)) :
    Lie.baseChangeGaloisEquiv k K G σ x ∈
      weightSpace p.inclusion (p.rootDatum.root (ρ σ a)) := by
  rw [weightSpace_eq_descended k K p j eT hT] at hx ⊢
  have hx' : x ∈ RelativeRoot.actionWeightSpace
      ((AutomorphicAction.conjugation j).baseChange b)
      (characterLattice.congr eT (p.rootDatum.root a)) := by
    rw [AutomorphicAction.baseChange_conjugation, RelativeRoot.actionWeightSpace_conjugation]
    exact hx
  have h := RelativeRoot.galois_mem_actionWeightSpace k K
    (AutomorphicAction.conjugation j) σ _ hx'
  rw [AutomorphicAction.baseChange_conjugation, RelativeRoot.actionWeightSpace_conjugation,
    ← hroot σ a] at h
  exact h

variable [LocallyOfFiniteType G.X.hom]

include hT hroot in
/-- Every simple root line contains a nonzero vector fixed by the semilinear Galois maps of
the stabilizer of the root. No finiteness of `K / k` is needed. -/
private theorem exists_stabilizer_fixed_simpleVector (a : p.base.support) :
    ∃ x : Additive (lieKernel G_K (CommRingCat.of K)),
      (x ∈ weightSpace p.inclusion (p.rootDatum.root a) ∧ x ≠ 0) ∧
        ∀ σ : K ≃ₐ[k] K, ρ σ a = a → Lie.baseChangeGaloisEquiv k K G σ x = x := by
  have hd : Module.finrank K (weightSpace p.inclusion (p.rootDatum.root a)) = 1 := by
    have he := (p.pinning.trivialization a).finrank_eq
    simpa using he.symm
  obtain ⟨x, hxW, hx0, hfix⟩ := Lie.exists_ne_zero_baseChangeGaloisEquiv_eq_of_finrank_eq_one
    k K G (weightSpace p.inclusion (p.rootDatum.root a)) hd {σ | ρ σ a = a}
    (fun σ hσ y hy => by
      have h := galois_mem_simpleWeightSpace k K p j eT hT ρ hroot σ a hy
      rwa [show ρ σ a = a from hσ] at h)
  exact ⟨x, ⟨hxW, hx0⟩, fun σ hσ => hfix σ hσ⟩

include hT hroot in
private theorem exists_galoisCompatible_simpleVectors :
    ∃ f : p.base.support → Additive (lieKernel G_K (CommRingCat.of K)),
      (∀ a : p.base.support, f a ∈ weightSpace p.inclusion (p.rootDatum.root a) ∧ f a ≠ 0) ∧
        ∀ (σ : K ≃ₐ[k] K) (a : p.base.support),
          Lie.baseChangeGaloisEquiv k K G σ (f a) = f (ρ σ a) := by
  let : MulAction (K ≃ₐ[k] K) p.base.support := MulAction.compHom _ ρ
  let : DistribMulAction (K ≃ₐ[k] K)
      (Additive (lieKernel G_K (CommRingCat.of K))) :=
    Lie.baseChangeGaloisAction k K G
  let P (a : p.base.support) (x : Additive (lieKernel G_K (CommRingCat.of K))) :=
    x ∈ weightSpace p.inclusion (p.rootDatum.root a) ∧ x ≠ 0
  have hP (σ : K ≃ₐ[k] K) (a : p.base.support)
      (x : Additive (lieKernel G_K (CommRingCat.of K))) (hx : P a x) :
      P (σ • a) (σ • x) := by
    refine ⟨galois_mem_simpleWeightSpace k K p j eT hT ρ hroot σ a hx.1, ?_⟩
    intro hz
    exact hx.2 ((Lie.baseChangeGaloisEquiv k K G σ).map_eq_zero_iff.mp hz)
  have hfixed (a : p.base.support) :
      ∃ x : Additive (lieKernel G_K (CommRingCat.of K)), P a x ∧
        ∀ σ : K ≃ₐ[k] K, σ • a = a → σ • x = x :=
    exists_stabilizer_fixed_simpleVector k K p j eT hT ρ hroot a
  obtain ⟨f, hf, he⟩ := equivariant_choice_of_stabilizer_fixed P hP hfixed
  exact ⟨f, hf, he⟩

omit [LocallyOfFiniteType G.X.hom] in
private def rootPinningOfVectors
    (f : p.base.support → Additive (lieKernel G_K (CommRingCat.of K)))
    (hf : ∀ a : p.base.support, f a ∈ weightSpace p.inclusion (p.rootDatum.root a) ∧ f a ≠ 0) :
    RootPinning p.inclusion p.rootDatum p.base where
  trivialization a := lineCoordinate (p.pinning.trivialization a) ⟨f a, (hf a).1⟩
    (fun h => (hf a).2 (congrArg Subtype.val h))

omit [LocallyOfFiniteType G.X.hom] in
private theorem rootPinningOfVectors_rootVector
    (f : p.base.support → Additive (lieKernel G_K (CommRingCat.of K)))
    (hf : ∀ a : p.base.support, f a ∈ weightSpace p.inclusion (p.rootDatum.root a) ∧ f a ≠ 0)
    (a : p.base.support) :
    (rootPinningOfVectors k K p f hf).rootVector a = f a := by
  change (1 : K) • f a = f a
  exact one_smul K (f a)

include hT hroot in
private theorem exists_galoisCompatible_rootPinning :
    ∃ q : RootPinning p.inclusion p.rootDatum p.base,
      ∀ (σ : K ≃ₐ[k] K) (a : p.base.support),
        Lie.baseChangeGaloisEquiv k K G σ (q.rootVector a) = q.rootVector (ρ σ a) := by
  obtain ⟨f, hf, he⟩ := exists_galoisCompatible_simpleVectors k K p j eT hT ρ hroot
  refine ⟨rootPinningOfVectors k K p f hf, fun σ a => ?_⟩
  simpa only [rootPinningOfVectors_rootVector] using he σ a

/-- For `G` locally of finite type over `k` and an arbitrary field extension `K / k`, choose
simple-root trivializations whose root vectors are compatible with every automorphism of
`K / k`. -/
def galoisCompatibleRootPinningOfLocallyOfFiniteType :
    RootPinning p.inclusion p.rootDatum p.base :=
  (exists_galoisCompatible_rootPinning k K p j eT hT ρ hroot).choose

/-- The chosen root vectors intertwine the supplied simple-root action with the semilinear
Galois maps of the Lie algebra. -/
theorem galoisCompatibleRootPinningOfLocallyOfFiniteType_galois
    (σ : K ≃ₐ[k] K) (a : p.base.support) :
    Lie.baseChangeGaloisEquiv k K G σ
        ((galoisCompatibleRootPinningOfLocallyOfFiniteType k K p j eT hT ρ hroot).rootVector a) =
      (galoisCompatibleRootPinningOfLocallyOfFiniteType k K p j eT hT ρ hroot).rootVector
        (ρ σ a) :=
  (exists_galoisCompatible_rootPinning k K p j eT hT ρ hroot).choose_spec σ a

/-- Repin the split group with the compatible root lines. The torus, inclusion, root datum and
base are those of the original pinning. -/
def galoisCompatibleRepinningOfLocallyOfFiniteType : SplitPinning G_K :=
  { p with pinning := galoisCompatibleRootPinningOfLocallyOfFiniteType k K p j eT hT ρ hroot }

/-- The repinning has Galois-compatible root vectors. -/
theorem galoisCompatibleRepinningOfLocallyOfFiniteType_rootVectors :
    RootVectorsGaloisCompatible k K
      (galoisCompatibleRepinningOfLocallyOfFiniteType k K p j eT hT ρ hroot) ρ :=
  galoisCompatibleRootPinningOfLocallyOfFiniteType_galois k K p j eT hT ρ hroot

/-- Normalized whole simple-root maps for the repinning. -/
def galoisCompatibleRootParametrizationsOfLocallyOfFiniteType :
    (galoisCompatibleRepinningOfLocallyOfFiniteType k K p j eT hT ρ hroot
      ).NormalizedSimpleRootParametrizations :=
  fun a => Classical.choice
    ((galoisCompatibleRepinningOfLocallyOfFiniteType k K p j eT hT ρ hroot
      ).nonempty_normalizedRootParametrization a)

/-- The normalized root maps of the repinning are compatible with the Galois action. -/
theorem galoisCompatibleRootParametrizationsOfLocallyOfFiniteType_compatible :
    RootMapsGaloisCompatible k K
      (galoisCompatibleRepinningOfLocallyOfFiniteType k K p j eT hT ρ hroot)
      (galoisCompatibleRootParametrizationsOfLocallyOfFiniteType k K p j eT hT ρ hroot) ρ :=
  rootMapsGaloisCompatible_of_rootVectors k K
    (galoisCompatibleRepinningOfLocallyOfFiniteType k K p j eT hT ρ hroot) j eT hT ρ hroot
    (galoisCompatibleRepinningOfLocallyOfFiniteType_rootVectors k K p j eT hT ρ hroot)
    (galoisCompatibleRootParametrizationsOfLocallyOfFiniteType k K p j eT hT ρ hroot)

end SplitPinning


section ClosurePinning

variable {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

local instance instIsAffineHomBaseChange_closurePinningData :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom := by
  change IsAffineHom (pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

namespace GaloisCompatiblePinningData

variable {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G)
    {J : Type u} [Finite J]
    {P : RootDatum J
      (characterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
      (cocharacterLattice ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))}
    (hP : IsRootDatumOf ((GroupScheme.baseChange (algebraBaseMap k K)).map i) P)
    [P.IsReduced]
    (ν₀ : cocharacterLattice T)
    (hν : ∀ a, P.root' a (cocharacterLattice.baseChange (algebraBaseMap k K) T ν₀) ≠ 0)
    (hG : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap k K)).obj G))
    (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T).toGrp)
    (hi : IsMaximalTorus (T := (CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
      ((GroupScheme.baseChange (algebraBaseMap k K)).map i))
    [LocallyOfFiniteType G.X.hom]

/-- Galois-compatible pinning data from a ground-field cocharacter that is regular after base
change, for `G` locally of finite type and an arbitrary field extension `K / k`: the base is
the one prescribed by the cocharacter, the action is the Galois action on roots, and the
pinning vectors and whole root maps are chosen compatibly. -/
def ofRegularCocharacterOfLocallyOfFiniteType : GaloisCompatiblePinningData k K G where
  pinning := SplitPinning.galoisCompatibleRepinningOfLocallyOfFiniteType k K
    (IsRootDatumOf.regularCocharacterPinning k K i hP
      (cocharacterLattice.baseChange (algebraBaseMap k K) T ν₀) hν hG hT hi) i
    (CategoryTheory.Iso.refl ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
    (regularCocharacterPinning_inclusion_eq i hP ν₀ hν hG hT hi)
    (IsRootDatumOf.descendedRegularCocharacterSimpleAction k K i hP ν₀ hν)
    (regularCocharacterPinning_action_root i hP ν₀ hν hG hT hi)
  torus := T
  inclusion := i
  torusIso := CategoryTheory.Iso.refl ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T)
  inclusion_eq := regularCocharacterPinning_inclusion_eq i hP ν₀ hν hG hT hi
  action := IsRootDatumOf.descendedRegularCocharacterSimpleAction k K i hP ν₀ hν
  action_root := regularCocharacterPinning_action_root i hP ν₀ hν hG hT hi
  rootVectors_compatible :=
    SplitPinning.galoisCompatibleRepinningOfLocallyOfFiniteType_rootVectors k K
      (IsRootDatumOf.regularCocharacterPinning k K i hP
        (cocharacterLattice.baseChange (algebraBaseMap k K) T ν₀) hν hG hT hi) i
      (CategoryTheory.Iso.refl ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
      (regularCocharacterPinning_inclusion_eq i hP ν₀ hν hG hT hi)
      (IsRootDatumOf.descendedRegularCocharacterSimpleAction k K i hP ν₀ hν)
      (regularCocharacterPinning_action_root i hP ν₀ hν hG hT hi)
  rootMaps := SplitPinning.galoisCompatibleRootParametrizationsOfLocallyOfFiniteType k K
    (IsRootDatumOf.regularCocharacterPinning k K i hP
      (cocharacterLattice.baseChange (algebraBaseMap k K) T ν₀) hν hG hT hi) i
    (CategoryTheory.Iso.refl ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
    (regularCocharacterPinning_inclusion_eq i hP ν₀ hν hG hT hi)
    (IsRootDatumOf.descendedRegularCocharacterSimpleAction k K i hP ν₀ hν)
    (regularCocharacterPinning_action_root i hP ν₀ hν hG hT hi)
  rootMaps_compatible :=
    SplitPinning.galoisCompatibleRootParametrizationsOfLocallyOfFiniteType_compatible k K
      (IsRootDatumOf.regularCocharacterPinning k K i hP
        (cocharacterLattice.baseChange (algebraBaseMap k K) T ν₀) hν hG hT hi) i
      (CategoryTheory.Iso.refl ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj T))
      (regularCocharacterPinning_inclusion_eq i hP ν₀ hν hG hT hi)
      (IsRootDatumOf.descendedRegularCocharacterSimpleAction k K i hP ν₀ hν)
      (regularCocharacterPinning_action_root i hP ν₀ hν hG hT hi)

end GaloisCompatiblePinningData

namespace TorusCentralizerTorusData

variable {A : CommGroupScheme (Spec (CommRingCat.of k))} {a : A.toGrp ⟶ G}
    (C : TorusCentralizerTorusData a) [LocallyOfFiniteType G.X.hom]

/-- The centralizer torus of a maximal split torus of a connected reductive group yields
Galois-compatible pinning data over every field extension over which the centralizer torus
splits; no finiteness of the extension is assumed. -/
theorem nonempty_galoisCompatiblePinningData_of_isSplitTorus
    (hA : IsSplitTorus A.toGrp) (hG : IsConnectedReductive G)
    (hT : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj C.torus).toGrp) :
    Nonempty (GaloisCompatiblePinningData k K G) := by
  have hGK : IsConnectedReductive ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) :=
    connectedReductiveFieldExtensionStatement k K G hG
  obtain ⟨J, hJ, P, hP, hred⟩ :=
    rootDatumExistence K ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) hGK _ hT _
      (C.isMaximalTorus_baseChange K)
  let : Finite J := hJ
  let : P.IsReduced := hred
  exact ⟨GaloisCompatiblePinningData.ofRegularCocharacterOfLocallyOfFiniteType C.inclusion hP
    (C.regularCocharacter hA)
    (hP.root'_ne_zero_of_isRegularCocharacter
      (C.regularCocharacter_baseChange_isRegular K hA hT))
    hGK hT (C.isMaximalTorus_baseChange K)⟩

end TorusCentralizerTorusData

end ClosurePinning

/-- A quasi-split group over a field `k` has Galois-compatible pinning data over every
algebraic closure `K` of `k`. -/
theorem quasiSplitClosurePinning : QuasiSplitClosurePinningStatement.{u} := by
  intro k K _ _ _ _ _ G _ hG
  let : Smooth G.X.hom := hG.isConnectedReductive.smooth
  obtain ⟨A, a, ha, C, c, hc, hclosed, hC⟩ :=
    hG.exists_maximalSplitTorus_with_torusCentralizer dynamicCentralizerReductive parabolicDynamic
  let D : TorusCentralizerTorusData a :=
    { torus := { toGrp := C, comm := hC.isCommMonObj }
      inclusion := c
      isTorus := hC
      isClosedSubgroup := hclosed
      represents := hc }
  obtain ⟨E, hE, hAE, hfin, -, hsplit⟩ := torusFiniteGaloisSplitting k C hC
  let : Field E := hE
  let : Algebra k E := hAE
  let : FiniteDimensional k E := hfin
  let : IsAlgClosed K := IsAlgClosure.isAlgClosed k
  let f : E →ₐ[k] K := IsAlgClosed.lift
  let : Algebra E K := f.toRingHom.toAlgebra
  have : IsScalarTower k E K := IsScalarTower.of_algebraMap_eq (fun x => (f.commutes x).symm)
  have htower : algebraBaseMap E K ≫ algebraBaseMap k E = algebraBaseMap k K := by
    unfold algebraBaseMap
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, ← IsScalarTower.algebraMap_eq k E K]
  have hsplitK : IsSplitTorus
      ((CommGroupScheme.baseChange (algebraBaseMap k K)).obj D.torus).toGrp :=
    IsSplitTorus.of_iso (StarActionFiniteStage.groupTowerIsoOf (algebraBaseMap k E)
      (algebraBaseMap E K) (algebraBaseMap k K) htower C)
      (hsplit.baseChange (algebraBaseMap E K))
  exact D.nonempty_galoisCompatiblePinningData_of_isSplitTorus ha.1.1 hG.isConnectedReductive
    hsplitK

end Langlands.GroupScheme
