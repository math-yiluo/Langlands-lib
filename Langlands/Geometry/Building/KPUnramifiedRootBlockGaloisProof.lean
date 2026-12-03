import Langlands.Geometry.Building.KPUnramifiedMoyPrasadLieGradingProof
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadGaloisInvariance
import Langlands.Geometry.Building.UnramifiedRootBlockLattice
import Langlands.Geometry.Building.UnramifiedRootBlockCoordinates
import Langlands.GroupScheme.Rational.RootPointLieGalois

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.GroupScheme.RelativeRoot
open Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable Langlands.BruhatTits.IntegralModels

namespace Langlands.Geometry.Building

set_option backward.isDefEq.respectTransparency false

attribute [local instance high] GenericLie.instIsScalarTower

section BlockQuotients

variable {k : Type u} [Field k]
    {v : Valuation k (WithZero (Multiplicative ℤ))}
    {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]

private theorem doubleFiltration_le_rootGroup (B : IntegerValuationBuildingData v H)
    (x : B.Apartment) (a : characterLattice B.S) (t : ℝ) :
    KPApartmentData.doubleFiltration (k := k) (G := H) B.apartment x a t ≤
      rootGroupPoints (k := k) B.i (2 • a) := by
  by_cases h : 2 • a ∈ relativeRoots B.i
  · rw [B.apartment.doubleFiltration_of_mem x a t h]
    exact B.apartment.filtration_le_rootGroupPoints x _ t
  · rw [B.apartment.doubleFiltration_of_not_mem x a t h]
    exact bot_le

private theorem doubleFiltration_antitone (B : IntegerValuationBuildingData v H)
    (x : B.Apartment) (a : characterLattice B.S) :
    Antitone (KPApartmentData.doubleFiltration (k := k) (G := H) B.apartment x a) := by
  intro r s hrs
  by_cases h : 2 • a ∈ relativeRoots B.i
  · rw [B.apartment.doubleFiltration_of_mem x a s h, B.apartment.doubleFiltration_of_mem x a r h]
    exact B.apartment.filtration_antitone x _ hrs
  · rw [B.apartment.doubleFiltration_of_not_mem x a s h]
    exact bot_le

set_option maxHeartbeats 3200000 in
private theorem rootBlockIsoOfCoordinates [Smooth H.X.hom] {R : Type u} [CommRing R]
    [Algebra R k] (B : IntegerValuationBuildingData v H) (x : B.Apartment)
    (a : relativeRoots B.i) {r s : ℝ}
    (hrs : r ≤ s) (hsr : s ≤ 2 * r)
    (hhigh : ∀ n : ℕ, 3 ≤ n → n • a.val ∉ relativeRoots B.i)
    (θ : rationalPoints H → GenericLie R H) (hθ : IsBlockVectorLie B.i a.val R θ)
    (Lr Ls : AddSubgroup (GenericLie R H))
    (Qr Qs : Subgroup (rationalPoints H))
    (hQr : ∀ g, g ∈ Qr ↔
      ∃ u ∈ B.filtration x a.val r, ∃ w ∈ B.apartment.doubleFiltration x a.val r, u * w = g)
    (hQs : ∀ g, g ∈ Qs ↔
      ∃ u ∈ B.filtration x a.val s, ∃ w ∈ B.apartment.doubleFiltration x a.val s, u * w = g)
    (θW : rationalPoints H → GenericLie R H)
    (hθW : θW = rootVectorLie B.i B.isMaximalSplitTorus.1.1
      (B.isMaximalSplitTorus.1.1.nsmul_ne_zero a.property.1 (by decide : (2 : ℕ) ≠ 0))
      (hasNoHigherRoots_two_nsmul hhigh) R)
    (hLr : ∀ X, X ∈ Lr ↔ ∃ u ∈ B.filtration x a.val r,
      ∃ w ∈ B.apartment.doubleFiltration x a.val r, θ u + θW w = X)
    (hLs : ∀ X, X ∈ Ls ↔ ∃ u ∈ B.filtration x a.val s,
      ∃ w ∈ B.apartment.doubleFiltration x a.val s, θ u + θW w = X) :
    HasMoyPrasadQuotientIsoOnProducts (B.filtration x a.val r)
      (B.apartment.doubleFiltration x a.val r) Qr Qs Lr Ls θ θW := by
  subst θW
  let hS := B.isMaximalSplitTorus.1.1
  let ha₂ := hS.nsmul_ne_zero a.property.1 (by decide : (2 : ℕ) ≠ 0)
  let h₂high := hasNoHigherRoots_two_nsmul hhigh
  refine hasMoyPrasadQuotientIsoOnProducts_of_centralProduct _ _
    (U := rootGroupPoints B.i a.val) (W := rootGroupPoints B.i (2 • a.val))
    (B.apartment.filtration_le_rootGroupPoints x _ _) (B.apartment.filtration_antitone x _ hrs)
    (doubleFiltration_le_rootGroup B x _ _) (doubleFiltration_antitone B x _ hrs)
    ?_ ?_ hθ.1 hθ.2.1 ?_ ?_ ?_ hQr hQs hLr hLs
  · intro w hw u hu
    exact RelativeRoot.double_subgroup_commute_of_noHigherRoots
      RelativeRoot.semigroupRealization RelativeRoot.semigroupCommutator
      RelativeRoot.cyclicRootFunctorComparison inferInstance hS B.i a.property.1 hhigh
      (Over.mk (𝟙 _)) w u hw hu
  · intro g hg hg₂
    by_cases h₂ : 2 • a.val ∈ relativeRoots B.i
    · rw [B.apartment.doubleFiltration_of_mem x a.val s h₂]
      exact B.apartment.filtration_antitone x _ hsr
        (B.mem_doubleFiltration_of_mem_filtration a h₂ x hg hg₂)
    · rw [rootGroupPoints_eq_bot_of_not_mem_relativeRoots B.i hS ha₂ h₂high h₂] at hg₂
      rw [B.apartment.doubleFiltration_of_not_mem x a.val s h₂]
      exact hg₂
  · exact fun g hg h hh => rootVectorLie_mul B.i hS ha₂ h₂high R hg hh
  · exact fun g hg hz => (rootVectorLie_eq_zero_iff B.i hS ha₂ h₂high R hg).mp hz
  · intro g hg w hw hzero
    let e := GenericLie.equiv R H
    have hv := (hθ.2.2 g hg).1
    have hw' := rootVectorLie_mem_weightSpace B.i hS ha₂ h₂high R hw
    have hone : e (θ g) + e (rootVectorLie B.i hS ha₂ h₂high R w) = 0 := by
      calc
        _ = e (θ g + rootVectorLie B.i hS ha₂ h₂high R w) := (e.map_add _ _).symm
        _ = 0 := hzero ▸ e.map_zero
    have heq : e (rootVectorLie B.i hS ha₂ h₂high R w) = -e (θ g) :=
      calc
        _ = (e (θ g) + e (rootVectorLie B.i hS ha₂ h₂high R w)) - e (θ g) := by abel
        _ = _ := by rw [hone, zero_sub]
    apply e.map_eq_zero_iff.mp
    have hdisj := disjoint_weightSpace_two_nsmul hS B.i a.property.1
    have hwV : e (rootVectorLie B.i hS ha₂ h₂high R w) ∈ weightSpace B.i a.val := by
      rw [heq]
      exact (weightSpace B.i a.val).neg_mem hv
    exact (Submodule.disjoint_def (R := CommRingCat.of k)
      (M := Additive (lieKernel H (CommRingCat.of k)))).mp hdisj _ hwV hw'

end BlockQuotients

section Transport

variable (k K : Type u) [Field k] [Field K] [Algebra k K]
    {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (i : T.toGrp ⟶ G) (σ : K ≃ₐ[k] K)

local notation "G_K" => CategoryTheory.Functor.obj (GroupScheme.baseChange (algebraBaseMap k K)) G
local notation "T_K" => CategoryTheory.Functor.obj (CommGroupScheme.baseChange (algebraBaseMap k K)) T
local notation "i_K" => CategoryTheory.Functor.map (GroupScheme.baseChange (algebraBaseMap k K)) i
local notation "ρ" => characterLattice.galoisRepresentation k K T σ

private local instance : IsAffineHom (G_K).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap k K))
  infer_instance

private theorem galois_mem_indivisibleRoots {a : characterLattice T_K}
    (ha : a ∈ indivisibleRoots i_K) : ρ a ∈ indivisibleRoots i_K := by
  refine ⟨(mem_roots_galois_iff k K i σ a).mpr ha.1, ?_⟩
  intro c hc m hm heq
  let ρ' := characterLattice.galoisRepresentation k K T σ⁻¹
  apply ha.2 (ρ' c) ((mem_roots_galois_iff k K i σ⁻¹ c).mpr hc) m hm
  have he := congrArg ρ' heq
  rw [map_nsmul, Representation.inv_self_apply] at he
  exact he

set_option maxHeartbeats 3200000 in
private theorem blockVectorLie_galois [Smooth (G_K).X.hom] (hT : IsSplitTorus (T_K).toGrp)
    (R : Type u) [CommRing R] [Algebra R K] {a b : characterLattice T_K}
    (hb : ρ a = b) (hb₀ : b ≠ 0) (hhigh : HasNoHigherRoots i_K (2 • b))
    {θa θb : rationalPoints G_K → GenericLie R G_K}
    (hθa : IsBlockVectorLie i_K a R θa) (hθb : IsBlockVectorLie i_K b R θb)
    {g : rationalPoints G_K} (hg : g ∈ rootGroupPoints i_K a)
    (hg' : rationalConjugate k K G σ g ∈ rootGroupPoints i_K b) :
    Lie.baseChangeGaloisEquiv k K G σ (GenericLie.equiv R G_K (θa g)) =
      GenericLie.equiv R G_K (θb (rationalConjugate k K G σ g)) := by
  subst b
  obtain ⟨hX, hpX⟩ := hθa.2.2 g hg
  obtain ⟨hY, hpY⟩ := hθb.2.2 _ hg'
  exact IsTorusCommutatorTangent.galois_eq_of_double k K G i σ hT hb₀ hhigh
    (X := ⟨_, hX⟩) (Y := ⟨_, hY⟩) hpX hpY

private theorem vectorLie_galois_of_bot (hT : IsSplitTorus (T_K).toGrp)
    (R : Type u) [CommRing R] [Algebra R K] {a b : characterLattice T_K}
    (hb : ρ a = b) (hb₀ : b ≠ 0) {g : rationalPoints G_K} {X Y : GenericLie R G_K}
    (hX : IsTorusCommutatorTangent i_K a ⊥ g (GenericLie.equiv R G_K X))
    (hY : IsTorusCommutatorTangent i_K b ⊥ (rationalConjugate k K G σ g)
      (GenericLie.equiv R G_K Y)) :
    Lie.baseChangeGaloisEquiv k K G σ (GenericLie.equiv R G_K X) =
      GenericLie.equiv R G_K Y := by
  subst b
  exact IsTorusCommutatorTangent.galois_eq_of_bot k K G i σ hT hb₀ hX hY

end Transport

private theorem transport_quotient_rep {M : Type u} [AddCommGroup M]
    {Lr Ls Lr' Ls' : AddSubgroup M} (S : M →+ M)
    (hle : Ls' ≤ Lr') (hS : ∀ X ∈ Ls, S X ∈ Ls')
    {Y X : Lr} {Y' : Lr'} (hY : S Y.val = Y'.val)
    (he : (QuotientAddGroup.mk Y : Lr ⧸ Ls.addSubgroupOf Lr) = QuotientAddGroup.mk X) :
    ∃ hX : S X.val ∈ Lr', (QuotientAddGroup.mk Y' : Lr' ⧸ Ls'.addSubgroupOf Lr') =
      QuotientAddGroup.mk ⟨S X.val, hX⟩ := by
  have hd : -Y.val + X.val ∈ Ls := by
    rw [QuotientAddGroup.eq, AddSubgroup.mem_addSubgroupOf] at he
    exact he
  have hd' := hS _ hd
  rw [map_add, map_neg, hY] at hd'
  have hX := Lr'.add_mem Y'.property (hle hd')
  rw [add_neg_cancel_left] at hX
  exact ⟨hX, QuotientAddGroup.eq.mpr hd'⟩

private theorem compatible_root_block_homomorphisms
    {I Γ M Δ : Type u} [Group Γ] [AddCommGroup M] (r s : ℝ≥0)
    (A W Q : I → ℝ≥0 → Subgroup Γ) (Lr Ls : I → AddSubgroup M)
    (θ θW : I → Γ → M) (C : Δ → Γ →* Γ) (S : Δ → M →+ M)
    (hQ : ∀ a g, g ∈ Q a r ↔ ∃ z ∈ A a r, ∃ w ∈ W a r, z * w = g)
    (hLr : ∀ a X, X ∈ Lr a ↔ ∃ z ∈ A a r, ∃ w ∈ W a r, θ a z + θW a w = X)
    (hLs : ∀ a X, X ∈ Ls a ↔ ∃ z ∈ A a s, ∃ w ∈ W a s, θ a z + θW a w = X)
    (hle : ∀ a, Ls a ≤ Lr a)
    (hiso : ∀ a, HasMoyPrasadQuotientIsoOnProducts (A a r) (W a r) (Q a r) (Q a s)
      (Lr a) (Ls a) (θ a) (θW a))
    (htr : ∀ σ a, ∃ b, (∀ v z, z ∈ A a v → C σ z ∈ A b v ∧ S σ (θ a z) = θ b (C σ z)) ∧
      (∀ v w, w ∈ W a v → C σ w ∈ W b v ∧ S σ (θW a w) = θW b (C σ w))) :
    ∃ φ : ∀ a, Q a r →* Multiplicative (Lr a ⧸ (Ls a).addSubgroupOf (Lr a)),
      (∀ a, Function.Surjective (φ a) ∧ (φ a).ker = (Q a s).subgroupOf (Q a r)) ∧
      ∀ (σ : Δ) (a : I) (g : Q a r) (X : Lr a), φ a g = Multiplicative.ofAdd (QuotientAddGroup.mk X) →
        ∃ (b : I) (hg : C σ g.val ∈ Q b r) (hX : S σ X.val ∈ Lr b),
          φ b ⟨C σ g.val, hg⟩ = Multiplicative.ofAdd (QuotientAddGroup.mk ⟨S σ X.val, hX⟩) := by
  unfold HasMoyPrasadQuotientIsoOnProducts at hiso
  choose φ hsurj hker hformula using hiso
  refine ⟨φ, fun a => ⟨hsurj a, hker a⟩, ?_⟩
  intro σ a g X hφ
  obtain ⟨b, hA, hW⟩ := htr σ a
  obtain ⟨z, hz, w, hw, hzw⟩ := (hQ a g.val).mp g.property
  have hzw' : C σ z * C σ w = C σ g.val := by rw [← map_mul, hzw]
  have hg' := (hQ b _).mpr ⟨_, (hA r z hz).1, _, (hW r w hw).1, hzw'⟩
  have hY := (hLr a _).mpr ⟨z, hz, w, hw, rfl⟩
  have hY' := (hLr b _).mpr ⟨_, (hA r z hz).1, _, (hW r w hw).1, rfl⟩
  have hYσ : S σ (θ a z + θW a w) = θ b (C σ z) + θW b (C σ w) := by
    rw [map_add, (hA r z hz).2, (hW r w hw).2]
  have hLsσ (Z : M) (hZ : Z ∈ Ls a) : S σ Z ∈ Ls b := by
    obtain ⟨v, hv, d, hd, heq⟩ := (hLs a Z).mp hZ
    refine (hLs b _).mpr ⟨_, (hA s v hv).1, _, (hW s d hd).1, ?_⟩
    rw [← heq, map_add, (hA s v hv).2, (hW s d hd).2]
  have heq : (QuotientAddGroup.mk (s := (Ls a).addSubgroupOf (Lr a))
      (⟨θ a z + θW a w, hY⟩ : Lr a)) = QuotientAddGroup.mk X :=
    congrArg Multiplicative.toAdd ((hformula a g z hz w hw hzw hY).symm.trans hφ)
  obtain ⟨hX', hclass⟩ := transport_quotient_rep (S σ) (hle b) hLsσ
    (Y' := (⟨θ b (C σ z) + θW b (C σ w), hY'⟩ : Lr b)) hYσ heq
  refine ⟨b, hg', hX', ?_⟩
  rw [hformula b ⟨_, hg'⟩ _ (hA r z hz).1 _ (hW r w hw).1 hzw' hY']
  exact congrArg Multiplicative.ofAdd hclass

set_option maxHeartbeats 8000000 in
/-- The Galois-compatible root-block isomorphisms over the unramified field. -/
theorem unramifiedRootBlockGalois : UnramifiedRootBlockGaloisStatement.{u} := by
  intro F _ _ _ _ G _ P t L y r s _hr hrs hsr Mr Ms hMr hMs hrpts hspts
  let K := inertiaFixedField F
  let 𝒪 := fixedFieldIntegers F
  let H := baseChanged F K G
  have : IsAffineHom H.X.hom := by
    change IsAffineHom (Limits.pullback.snd G.X.hom (algebraBaseMap F K))
    infer_instance
  let B : MaximalUnramified.BuildingData F H := L.buildingData
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  let x := L.e y
  let hT := L.centralizer_isTorus
  let hS := B.isMaximalSplitTorus.1.1
  let A (a : B.IndivisibleRoot) (v : ℝ≥0) : Subgroup (rationalPoints H) :=
    B.filtration x a.1.val v
  let W (a : B.IndivisibleRoot) (v : ℝ≥0) : Subgroup (rationalPoints H) :=
    B.apartment.doubleFiltration x a.1.val v
  let Q (a : L.buildingData.IndivisibleRoot) (v : ℝ≥0) :
      Subgroup (rationalPoints (baseChanged F (inertiaFixedField F) G)) :=
    L.buildingData.rootBlockSubgroup (L.e y) v a.1
  let Λ (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F)
      (baseChanged F (inertiaFixedField F) G)) (a : L.buildingData.IndivisibleRoot) :
      AddSubgroup (GenericLie (fixedFieldIntegers F) (baseChanged F (inertiaFixedField F) G)) :=
    (M.lieLattice ⊓ L.buildingData.rootLieSpace a.1).toAddSubgroup
  let C (σ : K ≃ₐ[F] K) : rationalPoints H →* rationalPoints H :=
    (rationalConjugate F K G σ).toMonoidHom
  let S (σ : K ≃ₐ[F] K) : GenericLie 𝒪 H →+ GenericLie 𝒪 H :=
    { toFun := genericLieGaloisConjugate G σ
      map_zero' := (Lie.baseChangeGaloisEquiv F K G σ).toAddEquiv.map_zero
      map_add' := (Lie.baseChangeGaloisEquiv F K G σ).toAddEquiv.map_add }
  have hreal := fun a : B.IndivisibleRoot =>
    RelativeRoot.rootSubgroupRealization K H B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus a.1.val a.1.property
  choose U j hjrep hjcl _hjsmooth _hjconnected _hjunipotent _hjsplit _hjstable hjLie using hreal
  have : ∀ a, IsAffineHom (U a).X.hom := fun a => (hjcl a).isAffineHom
  have hblock := fun (a : B.IndivisibleRoot) (v : ℝ≥0) =>
    exists_rootBlockModel multipliableRootBlockModel B x a.1 (j a) (hjrep a) v
  choose N hN _hNconnected hNpts hNcong using hblock
  have hQ (a : B.IndivisibleRoot) (v : ℝ≥0) (g : rationalPoints H) :
      g ∈ Q a v ↔ ∃ z ∈ A a v, ∃ w ∈ W a v, z * w = g := by
    exact (B.mem_rootBlockSubgroup_iff_of_points x v a.1 _ (hNpts a v) g).trans
      (KPApartmentData.mem_filtrationBlock B.apartment)
  let D (v : ℝ≥0) (a : B.IndivisibleRoot) : Submodule 𝒪 (GenericLie 𝒪 H) :=
    (N a v).lieLattice.map (GenericLie.map 𝒪 (j a))
  have hD (v : ℝ≥0) (a : B.IndivisibleRoot) : D v a ≤ B.rootLieSpace a.1 := by
    rintro _ ⟨Z, -, rfl⟩
    exact RelativeRoot.map_mem_of_hasLieImage 𝒪 (hjrep a) (hjLie a) Z
  have hΛ (v : ℝ≥0) (M : IntegralModel 𝒪 K H) (hM : M.IsSmooth)
      (hMpts : M.integralPoints = B.minimalCongruentMoyPrasad hT x v)
      (a : B.IndivisibleRoot) : M.lieLattice ⊓ B.rootLieSpace a.1 = D v a := by
    have hsum := B.lieLattice_eq_minimalCongruentTorusLie_sup_iSup hT x v M hM hMpts U j
      (fun a => N a v) (fun a => hN a v) (fun a => hNpts a v)
      (fun a => by simpa only [PNat.val_ofNat, Nat.cast_one] using hNcong a v 1)
    exact B.inf_rootLieSpace_eq_of_iSup (D v)
      (B.minimalCongruentTorusLie_le_zeroWeightLieSpace hT v) (hD v) hsum a
  have hhigh (a : B.IndivisibleRoot) (n : ℕ) (hn : 3 ≤ n) :
      n • a.1.val ∉ relativeRoots B.i :=
    (relativeRootSystem K H B.isConnectedReductive B.S B.i
      B.isMaximalSplitTorus).nsmul_not_mem_of_three_le a.1.property hn
  have ha₂ (a : B.IndivisibleRoot) : 2 • a.1.val ≠ 0 :=
    hS.nsmul_ne_zero a.1.property.1 (by decide : (2 : ℕ) ≠ 0)
  let θW (a : B.IndivisibleRoot) : rationalPoints H → GenericLie 𝒪 H :=
    rootVectorLie B.i hS (ha₂ a) (hasNoHigherRoots_two_nsmul (hhigh a)) 𝒪
  have hWcomm (a : B.IndivisibleRoot) (w : rationalPoints H)
      (hw : w ∈ rootGroupPoints B.i (2 • a.1.val)) :
      IsTorusCommutatorTangent B.i (2 • a.1.val) ⊥ w (GenericLie.equiv 𝒪 H (θW a w)) :=
    rootVectorLie_commutator (k := K) (S := B.S) (H := H) B.i hS (a := 2 • a.1.val)
      (ha₂ a) (hasNoHigherRoots_two_nsmul (hhigh a)) 𝒪 hw
  have hcoords := fun a : B.IndivisibleRoot =>
    B.exists_blockVectorLie_of_models a.1 (hhigh a) (hjrep a) x (N a) (hN a) (hNpts a)
  choose θ hθ hcoord using hcoords
  have hL (v : ℝ≥0) (M : IntegralModel 𝒪 K H) (hM : M.IsSmooth)
      (hMpts : M.integralPoints = B.minimalCongruentMoyPrasad hT x v)
      (a : B.IndivisibleRoot) (X : GenericLie 𝒪 H) : X ∈ Λ M a ↔
      ∃ z ∈ A a v, ∃ w ∈ W a v, θ a z + θW a w = X := by
    change X ∈ M.lieLattice ⊓ B.rootLieSpace a.1 ↔ _
    rw [hΛ v M hM hMpts a]
    exact hcoord a v X
  have hLr := hL r Mr hMr hrpts
  have hLs := hL s Ms hMs hspts
  have hrs' : (r : ℝ) ≤ s := NNReal.coe_le_coe.mpr hrs
  have hsr' : (s : ℝ) ≤ 2 * (r : ℝ) := by exact_mod_cast hsr
  have hiso (a : B.IndivisibleRoot) : HasMoyPrasadQuotientIsoOnProducts (A a r) (W a r)
      (Q a r) (Q a s) (Λ Mr a) (Λ Ms a) (θ a) (θW a) := by
    exact rootBlockIsoOfCoordinates (k := K) (v := MaximalUnramified.valuation F)
      (H := H) (R := 𝒪) B x a.1 (r := (r : ℝ)) (s := (s : ℝ)) hrs' hsr'
      (hhigh a) (θ a) (hθ a) (Λ Mr a) (Λ Ms a) (Q a r) (Q a s) (hQ a r) (hQ a s)
      (θW a) rfl (hLr a) (hLs a)
  have hsrL (a : B.IndivisibleRoot) : Λ Ms a ≤ Λ Mr a := by
    intro Z hZ
    obtain ⟨v, hv, d, hd, heq⟩ := (hLs a Z).mp hZ
    exact (hLr a Z).mpr ⟨v, B.apartment.filtration_antitone x a.1.val hrs' hv,
      d, doubleFiltration_antitone B x a.1.val hrs' hd, heq⟩
  have htr (σ : K ≃ₐ[F] K) (a : B.IndivisibleRoot) :
      ∃ b : B.IndivisibleRoot,
        (∀ v z, z ∈ A a v → C σ z ∈ A b v ∧ S σ (θ a z) = θ b (C σ z)) ∧
        (∀ v w, w ∈ W a v → C σ w ∈ W b v ∧ S σ (θW a w) = θW b (C σ w)) := by
    let ρ : characterLattice B.S →ₗ[ℤ] characterLattice B.S :=
      characterLattice.galoisRepresentation F K t.T σ
    have ha' : ρ a.1.val ∈ indivisibleRoots B.i :=
      galois_mem_indivisibleRoots F K t.iT σ a.property
    let b : B.IndivisibleRoot := ⟨⟨ρ a.1.val, ha'.1⟩, ha'⟩
    have hb : ρ a.1.val = b.1.val := rfl
    have hb₂ : ρ ((2 : ℕ) • a.1.val) = (2 : ℕ) • b.1.val :=
      ρ.toAddMonoidHom.map_nsmul 2 a.1.val
    have hfil (χ : characterLattice B.S) (v : ℝ) (z : rationalPoints H)
        (hz : z ∈ B.filtration x χ v) : C σ z ∈ B.filtration x (ρ χ) v :=
      L.rationalConjugate_mem_filtration σ y χ v z hz
    have hA (v : ℝ≥0) (z : rationalPoints H) (hz : z ∈ A a v) : C σ z ∈ A b v :=
      hfil a.1.val v z hz
    have hW (v : ℝ≥0) (w : rationalPoints H) (hw : w ∈ W a v) : C σ w ∈ W b v := by
      change w ∈ B.apartment.doubleFiltration x a.1.val v at hw
      change C σ w ∈ B.apartment.doubleFiltration x b.1.val v
      by_cases h₂ : 2 • a.1.val ∈ relativeRoots B.i
      · have h₂' : 2 • b.1.val ∈ relativeRoots B.i := by
          rw [← hb₂]
          exact (mem_roots_galois_iff F K t.iT σ (2 • a.1.val)).mpr h₂
        rw [B.apartment.doubleFiltration_of_mem x _ _ h₂] at hw
        rw [B.apartment.doubleFiltration_of_mem x _ _ h₂', ← hb₂]
        exact hfil _ _ w hw
      · rw [B.apartment.doubleFiltration_of_not_mem x _ _ h₂, Subgroup.mem_bot] at hw
        rw [hw, map_one]
        exact Subgroup.one_mem _
    have hV (v : ℝ≥0) (z : rationalPoints H) (hz : z ∈ A a v) :
        S σ (θ a z) = θ b (C σ z) := by
      have hz' := B.apartment.filtration_le_rootGroupPoints x a.1.val v hz
      have hcz := B.apartment.filtration_le_rootGroupPoints x b.1.val v (hA v z hz)
      have he := blockVectorLie_galois F K t.iT σ hS 𝒪 hb b.1.property.1
        (hasNoHigherRoots_two_nsmul (hhigh b)) (hθ a) (hθ b) hz' hcz
      exact congrArg (GenericLie.equiv 𝒪 H).symm he
    have hC (v : ℝ≥0) (w : rationalPoints H) (hw : w ∈ W a v) :
        S σ (θW a w) = θW b (C σ w) := by
      have hw' := doubleFiltration_le_rootGroup B x a.1.val v hw
      have hcw := doubleFiltration_le_rootGroup B x b.1.val v (hW v w hw)
      have he := vectorLie_galois_of_bot F K t.iT σ hS 𝒪 hb₂ (ha₂ b)
        (X := θW a w) (Y := θW b (C σ w)) (hWcomm a w hw') (hWcomm b (C σ w) hcw)
      exact congrArg (GenericLie.equiv 𝒪 H).symm he
    exact ⟨b, fun v z hz => ⟨hA v z hz, hV v z hz⟩, fun v w hw => ⟨hW v w hw, hC v w hw⟩⟩
  have h := compatible_root_block_homomorphisms (I := B.IndivisibleRoot) (Γ := rationalPoints H)
    (M := GenericLie 𝒪 H) (Δ := K ≃ₐ[F] K) r s A W Q (Λ Mr) (Λ Ms) θ θW C S
    (fun a => hQ a r) hLr hLs hsrL hiso htr
  obtain ⟨φ, hφ, hcomp⟩ := h
  let ψ : ∀ a : L.buildingData.IndivisibleRoot,
      L.buildingData.rootBlockSubgroup (L.e y) r a.1 →*
        Multiplicative ((Mr.lieLattice ⊓ L.buildingData.rootLieSpace a.1).toAddSubgroup ⧸
          (Ms.lieLattice ⊓ L.buildingData.rootLieSpace a.1).toAddSubgroup.addSubgroupOf
            (Mr.lieLattice ⊓ L.buildingData.rootLieSpace a.1).toAddSubgroup) := by
    intro a
    exact φ a
  refine ⟨ψ, ?_, ?_⟩
  · intro a
    set_option backward.isDefEq.respectTransparency true in
      with_reducible exact hφ a
  · intro σ a g X hclass
    change φ a g = Multiplicative.ofAdd (QuotientAddGroup.mk X) at hclass
    obtain ⟨b, hg, hX, he⟩ := hcomp σ a g X hclass
    refine ⟨b, hg, hX, ?_⟩
    let g' : Q b r := ⟨rationalConjugate F K G σ g.val, hg⟩
    let X' : Λ Mr b := ⟨genericLieGaloisConjugate G σ X.val, hX⟩
    have hp : (⟨C σ g.val, hg⟩ : Q b r) = g' :=
      Subtype.ext (congrFun (MulEquiv.coe_toMonoidHom (rationalConjugate F K G σ)) g.val)
    have hq : (⟨S σ X.val, hX⟩ : Λ Mr b) = X' := Subtype.ext rfl
    rw [hp, hq] at he
    set_option backward.isDefEq.respectTransparency true in
      with_reducible exact he

end Langlands.Geometry.Building
