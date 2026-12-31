import Langlands.Geometry.Building.TameDescent.CyclicWeilDescent
import Langlands.Geometry.Building.TameDescent.FiniteGroupBuildingProof
import Langlands.Geometry.Building.TameDescent.MoyPrasadDescentProof
import Langlands.Geometry.Building.TameDescent.WeilRootFibers
import Langlands.Geometry.Building.TameDescent.WeilTorusFiltration
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadProduct
import Langlands.GroupScheme.Rational.TorusCentralizerConjugacy
import Langlands.GroupScheme.Rational.TorusCentralizerFactorization
import Langlands.LocalField.ValuativeInfinite

/-! # Positive depth under a cyclic fixed-point embedding

The split torus and root arguments adapt the comparison of
`MoyPrasadDescentReduction` to an abstract finite extension. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
set_option synthInstance.maxHeartbeats 30000
set_option maxRecDepth 5000

namespace Langlands.Geometry.Building


namespace CyclicWeil

private theorem mem_conj_iff {A : Type*} [Group A] (P : Subgroup A) (g x : A) :
    x ∈ P.map (MulAut.conj g).toMonoidHom ↔ g⁻¹ * x * g ∈ P := by
  constructor
  · rintro ⟨y, hy, rfl⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    change y ∈ P at hy
    convert hy using 1
    group
  · intro hx
    refine ⟨_, hx, ?_⟩
    simp only [MulEquiv.coe_toMonoidHom, MulAut.conj_apply]
    group

private theorem translate {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {Γ : Type u} [Group Γ]
    {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {θ : Γ →* Aut H} {c : G ⟶ H} (hRep : IsFixedPointRepresentation θ c)
    (g : rationalPoints G) (h : rationalPoints H)
    {P : Subgroup (rationalPoints G)} {Y : Subgroup (rationalPoints H)}
    (hp : MaximalUnramified.IsFixedPointDescent F θ c P (Y.map (MulAut.conj h).toMonoidHom)) :
    MaximalUnramified.IsFixedPointDescent F θ c (P.map (MulAut.conj g).toMonoidHom)
      (Y.map (MulAut.conj (rationalPoints.map c g * h)).toMonoidHom) := by
  let z := rationalPoints.map c g
  have hm : Y.map (MulAut.conj (rationalPoints.map c g * h)).toMonoidHom =
      (Y.map (MulAut.conj h).toMonoidHom).map (MulAut.conj z).toMonoidHom := by
    rw [Subgroup.map_map, map_mul]
    rfl
  rw [hm]
  constructor
  · intro t
    have hz : rationalPoints.map (θ t).asIso.hom z = z := (hRep.2 _ _).mp ⟨g, rfl⟩ t
    have he : (rationalPoints.map (θ t).asIso.hom).comp (MulAut.conj z).toMonoidHom =
        (MulAut.conj z).toMonoidHom.comp (rationalPoints.map (θ t).asIso.hom) := by
      apply MonoidHom.ext
      intro x
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, MulAut.conj_apply, map_mul,
        map_inv, hz]
    rw [Subgroup.map_map, he, ← Subgroup.map_map, hp.stable t]
  · ext x
    simp only [hp.eq_comap, Subgroup.mem_comap, mem_conj_iff, map_mul, map_inv, z]

private theorem isCentral_of_rationalCommute {k : Type u} [Field k] [Infinite k]
    {Z J : GroupScheme (Spec (CommRingCat.of k))} (hZ : IsConnectedReductive Z)
    (hJ : IsConnectedReductive J) (i : Z ⟶ J)
    (hComm : ∀ (z : rationalPoints Z) (y : rationalPoints J),
      Commute (rationalPoints.map i z) y) : IsCentral i := by
  have : IsAffineHom J.X.hom := hJ.isAffineHom
  have hTrivial := commutatorMap_eq_one_of_rationalCommute hZ hJ i (𝟙 J) fun z y => by
    simpa only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id] using hComm z y
  intro T x T' a y
  have he := commutatorMap_lift i (𝟙 J) (a ≫ x) y
  rw [hTrivial, MonObj.comp_one, Grp.id_hom_hom, Category.comp_id, Category.assoc] at he
  exact mul_inv_eq_iff_eq_mul.mp (mul_inv_eq_one.mp he.symm)

section WeilComparison

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (L : Type u) [Field L] [Algebra (UnramifiedClosure F) L]
  [FiniteDimensional (UnramifiedClosure F) L]

local notation "K" => UnramifiedClosure F
local notation "Θ" => L ≃ₐ[K] L

omit [FiniteDimensional (UnramifiedClosure F) L] in
private theorem coprime_finrank_fixedField_residue
    (hL : ¬ ringChar 𝓀[F] ∣ Module.finrank K L) :
    (Module.finrank K L).Coprime (ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F))) := by
  let κ := IsLocalRing.ResidueField (fixedFieldIntegers F)
  let : Algebra 𝓀[F] κ := (residueToFixedField F).toAlgebra
  change (Module.finrank K L).Coprime (ringChar κ)
  rw [← Algebra.ringChar_eq 𝓀[F] κ, Nat.coprime_comm,
    (CharP.prime_ringChar 𝓀[F]).coprime_iff_not_dvd]
  exact hL

variable (G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
  [IsAffineHom G.X.hom] [Smooth G.X.hom]

local notation "H" => weilRestriction (UnramifiedClosure F) L (baseChanged (UnramifiedClosure F) L G)
local notation "evalK" => weilRationalPointsEquiv K L (baseChanged K L G)

/-- A central split torus stays central under the homomorphism to the Weil
restriction characterized by scalar extension on rational points. -/
private theorem weilCentralSplitToriCentral [IsGalois K L] (hG : IsConnectedReductive G)
    (c : G ⟶ H) (hc : ∀ g, evalK (rationalPoints.map c g) = rationalExtend K L G g) :
    IsCentralSplitToriCentral c := by
  intro Z i hZ hi
  have : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite K :=
    Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  have hH : IsConnectedReductive H := isConnectedReductive_weilRestriction K L
    (baseChanged K L G) (isConnectedReductive_baseChanged K L G hG)
  refine isCentral_of_rationalCommute hZ.1.isConnectedReductive hH (i ≫ c) fun z y => ?_
  let ev : rationalPoints H ≃* rationalPoints (baseChanged K L G) := evalK
  have hm : rationalPoints.map (i ≫ c) z =
      rationalPoints.map c (rationalPoints.map i z) := by
    simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
  have hMap : ev (rationalPoints.map (i ≫ c) z) =
      rationalPoints.map ((GroupScheme.baseChange (baseMap K L)).map i)
        (rationalExtend K L Z.toGrp z) := by
    exact (congrArg ev hm).trans ((hc _).trans (rationalExtend_map K L i z))
  have hy := (hi.baseChange (baseMap K L)).map_mem_center (rationalExtend K L Z.toGrp z)
  apply (commute_map_iff ev.injective).mp
  rw [hMap]
  exact (Subgroup.mem_center_iff.mp hy (ev y)).symm

section Tori

variable [IsGalois (UnramifiedClosure F) L]
  [IsAffineHom (weilRestriction (UnramifiedClosure F) L
    (baseChanged (UnramifiedClosure F) L G)).X.hom]
  (BG : MaximalUnramified.BuildingData F G) (hZG : IsTorus BG.centralizer.Z)
  (BH : MaximalUnramified.BuildingData F (weilRestriction (UnramifiedClosure F) L (baseChanged (UnramifiedClosure F) L G))) (hZH : IsTorus BH.centralizer.Z)
  (c : G ⟶ weilRestriction (UnramifiedClosure F) L (baseChanged (UnramifiedClosure F) L G))
  (hc : ∀ g, weilRationalPointsEquiv (UnramifiedClosure F) L
    (baseChanged (UnramifiedClosure F) L G) (rationalPoints.map c g) =
      rationalExtend (UnramifiedClosure F) L G g)
  (h : rationalPoints (weilRestriction (UnramifiedClosure F) L (baseChanged (UnramifiedClosure F) L G))) (f₀ : BG.S ⟶ BH.S)
  (hS : CommGroupScheme.groupHom f₀ ≫ BH.i ≫
    (GroupScheme.innerIso (weilRestriction (UnramifiedClosure F) L (baseChanged (UnramifiedClosure F) L G)) h).hom = BG.i ≫ c)

local notation "w" => BH.i ≫ Iso.hom (GroupScheme.innerIso H h)
local notation "j" => BH.centralizer.j ≫ Iso.hom (GroupScheme.innerIso H h)

omit [IsGalois (UnramifiedClosure F) L] in
private theorem torusCentralizer_innerIso_isRepresentedBy :
    (torusCentralizer w).IsRepresentedBy j :=
  BH.centralizer.isRepresentedBy.torusCentralizer_of_iso_square (Iso.refl _) (GroupScheme.innerIso H h)
    (Category.id_comp _).symm

omit [IsGalois (UnramifiedClosure F) L] in
include hS hc hZG hZH in
private theorem exists_weilSplitTorusActions
    (θ : Θ →* Aut H) (hRep : IsFixedPointRepresentation θ c) :
    ∃ u : Θ → (BH.S ⟶ BH.S),
      ∀ t, CommGroupScheme.groupHom (u t) ≫ w = w ≫ (θ t).asIso.hom := by
  have : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite K :=
    Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  have hIso (t : Θ) : ∃ b : BH.S.toGrp ≅ BH.S.toGrp,
      b.hom ≫ w = w ≫ (θ t).asIso.hom := by
    refine exists_splitTorusIso_of_fixedPoints evalK BG.isMaximalSplitTorus.1.1
      BG.centralizer.isRepresentedBy hc hS hZG
      (BH.isMaximalSplitTorus.comp_iso (GroupScheme.innerIso H h)) hZH
      (torusCentralizer_innerIso_isRepresentedBy F L G BH h)
      (BH.centralizer.isClosedSubgroup.comp_iso (GroupScheme.innerIso H h)) (θ t).asIso ?_
    intro x
    exact (hRep.2 _ _).mp ⟨rationalPoints.map BG.i x, rfl⟩ t
  exact ⟨fun t => Additive.ofMul (hIso t).choose.hom, fun t => (hIso t).choose_spec⟩

include hS hc in
private theorem weilBuildingTorusFiltration_comap_eq (hcm : Mono c.hom.hom)
    (hL : ¬ ringChar 𝓀[F] ∣ Module.finrank K L) {r : ℝ≥0} (hr : 0 < r) :
    (((BH.minimalCongruentTorusFiltration hZH r).map (rationalPoints.map BH.centralizer.j)).map
      (MulAut.conj h).toMonoidHom).comap (rationalPoints.map c) =
    (BG.minimalCongruentTorusFiltration hZG r).map (rationalPoints.map BG.centralizer.j) := by
  have : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite K :=
    Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  have hEq := weilTorusFiltration_comap_eq F L (BG.centralizerTorus hZG) (BH.centralizerTorus hZH)
    BG.i w BG.isMaximalSplitTorus.1.1 BH.isMaximalSplitTorus.1.1
    BG.centralizer.j hZG BG.centralizer.isRepresentedBy BG.centralizer.isClosedSubgroup
    j hZH (torusCentralizer_innerIso_isRepresentedBy F L G BH h)
    (BH.centralizer.isClosedSubgroup.comp_iso (GroupScheme.innerIso H h)) c (_hcm := hcm) hc
    (CommGroupScheme.groupHom f₀) hS (coprime_finrank_fixedField_residue F L hL) hr
  have hMap : rationalPoints.map j =
      (MulAut.conj h).toMonoidHom.comp (rationalPoints.map BH.centralizer.j) := by
    ext z
    rw [rationalPoints.map_comp_apply, MonoidHom.comp_apply, rationalPoints.map_apply,
      comp_innerIso_hom, constantPoint_self]
    rfl
  rw [hMap] at hEq
  rw [Subgroup.map_map]
  exact hEq

end Tori

end WeilComparison

end CyclicWeil

open CyclicWeil

/-- Cyclic fixed-point descent over a maximal unramified field, with arbitrary
translates of the initial apartment. -/
theorem cyclicWeilDescent : CyclicWeilDescentStatement.{u} := by
  intro F _ _ _ _ L _ _ _ _ hCyc hL G _ hG
  let : Smooth G.X.hom := hG.smooth
  intro H θ c hRep hθ hc BG hZG BH hZH ρ hρ
  let K := UnramifiedClosure F
  have hH : IsConnectedReductive H := isConnectedReductive_weilRestriction K L
    (baseChanged K L G) (isConnectedReductive_baseChanged K L G hG)
  have hcard : ¬ ringChar 𝓀[F] ∣ Nat.card (L ≃ₐ[K] L) := by
    rw [IsGalois.card_aut_eq_finrank K L]
    exact hL
  have hCentral := weilCentralSplitToriCentral F L G hG c hc
  let : IsAffineHom H.X.hom := hH.isAffineHom
  obtain ⟨emb, hEmb, _⟩ := finiteGroupBuilding F H hH (L ≃ₐ[K] L) hcard θ G c hRep G (𝟙 G)
    (by change IsOpenImmersion (𝟙 G.X.left); infer_instance) hG
    (by rw [Category.id_comp]; exact hCentral) BH BG ρ hρ
  rw [Category.id_comp] at hEmb
  obtain ⟨h, f₀, a, hS, hA, _⟩ := hEmb.apartments 1
  rw [innerIso_one_hom, Category.id_comp] at hS
  have hA' (y : BG.Apartment) : emb (BG.apartmentMap y) = h • BH.apartmentMap (a y) := by
    have he := hA y
    change emb ((1 : rationalPoints G) • BG.apartmentMap y) = _ at he
    rw [one_smul] at he
    exact he
  refine ⟨emb, hEmb, fun g => ⟨rationalPoints.map c g * h, a, ?_, ?_⟩⟩
  · intro x
    rw [hEmb.equivariant, hA', mul_smul]
  intro x r hr
  apply translate hRep g h
  let T := BH.S
  let w : T.toGrp ⟶ H := BH.i ≫ (H.innerIso h).hom
  let Z := BG.centralizerTorus hZG
  let j : Z.toGrp ⟶ G := BG.centralizer.j
  let s : BG.S ⟶ Z := Additive.ofMul (torusCentralizerFactor BG.i BG.centralizer.isRepresentedBy)
  let : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  let : Infinite K := Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  have hFactor : CommGroupScheme.groupHom f₀ ≫ w = BG.i ≫ c := hS
  have hs : CommGroupScheme.groupHom s ≫ j = BG.i :=
    torusCentralizerFactor_comp BG.i BG.centralizer.isRepresentedBy
  have hsMax : IsMaximalSplitTorus (CommGroupScheme.groupHom s ≫ j) :=
    hs.symm ▸ BG.isMaximalSplitTorus
  have hsCent : (torusCentralizer (CommGroupScheme.groupHom s ≫ j)).IsRepresentedBy j := by
    rw [hs]
    exact BG.centralizer.isRepresentedBy
  obtain ⟨u, hu⟩ := exists_weilSplitTorusActions F L G BG hZG BH hZH c hc h f₀ hS θ hRep
  obtain ⟨v, hv, hvS⟩ := exists_weilEvaluation_torusFactor K L (G := G)
    (S := BG.S) (T := T) (Z := Z) BG.i BG.isMaximalSplitTorus.1.1 w c f₀ hFactor hc
    j BG.centralizer.isRepresentedBy s hs
  have hWt (b : characterLattice T) : b ∈ roots w ↔ b ∈ relativeRoots BH.i := by
    have hSquare : BH.i ≫ (H.innerIso h).hom = CommGroupScheme.groupHom (Iso.refl T).hom ≫ w :=
      (Category.id_comp w).symm
    rw [relativeRoots_eq_roots]
    simpa only [characterLattice.congr_apply, Iso.refl_inv, Category.id_comp] using
      roots_mem_of_transport_iff (i := BH.i) (j := w) (Iso.refl T) (H.innerIso h) hSquare b
  have hRestrict : (fun b => f₀ ≫ b) '' roots w = relativeRoots BG.i :=
    weilRoots_image_restrict K L (G := G) (S := BG.S) (T := T) (Z := Z)
      BG.i BG.isMaximalSplitTorus.1.1 w BH.isMaximalSplitTorus.1.1 f₀ s j hs
      BG.centralizer.isRepresentedBy v hv hvS
  have hRoots (b : characterLattice T) (hb : b ∈ relativeRoots BH.i) :
      f₀ ≫ b ∈ relativeRoots BG.i := by
    rw [← hRestrict]
    exact ⟨b, (hWt b).mpr hb, rfl⟩
  have hOnto (b : characterLattice BG.S) (hb : b ∈ relativeRoots BG.i) :
      ∃ b' ∈ relativeRoots BH.i, f₀ ≫ b' = b := by
    rw [← hRestrict] at hb
    obtain ⟨b', hb', hb'eq⟩ := hb
    exact ⟨b', (hWt b').mp hb', hb'eq⟩
  have hFibers (b : characterLattice T) (hb : b ∈ relativeRoots BH.i)
      (b' : characterLattice T) (hb' : b' ∈ relativeRoots BH.i) (he : f₀ ≫ b = f₀ ≫ b') :
      ∃ t : L ≃ₐ[K] L, b' = u t ≫ b :=
    weilRoots_fiber_transitive K L (G := G) (S := BG.S) (T := T) (Z := Z)
      hG hZG w BH.isMaximalSplitTorus.1.1 j s f₀ BG.centralizer.isClosedSubgroup hsMax hsCent
      v hv hvS θ hθ u hu b ((hWt b).mpr hb) b' ((hWt b').mpr hb') he
  have hU (t : L ≃ₐ[K] L) :
      CommGroupScheme.groupHom (u t) ≫ BH.i ≫ (H.innerIso h).hom =
        BH.i ≫ (H.innerIso h).hom ≫ (θ t).asIso.hom := by
    simpa only [w, Category.assoc] using hu t
  have hOrd := weilBuildingTorusFiltration_comap_eq F L G BG hZG BH hZH c hc h f₀ hS
    hRep.1 hL hr
  let f : characterLattice BG.S → DepthIndex := fun _ => DepthIndex.ord r
  have hf : KPApartmentData.IsDepthConcave (i := BG.i) f := by
    intro b _ b' _ _
    dsimp only [f]
    rw [DepthIndex.ord_add_ord, DepthIndex.ord_le_ord]
    exact le_add_of_nonneg_right r.coe_nonneg
  have hf₀ : 0 < f 0 := by
    rw [← DepthIndex.ord_zero]
    exact DepthIndex.ord_lt_ord.mpr hr
  have ht : Subgroup.comap (rationalPoints.map c)
      (((BH.depthTorusFiltration hZH (f 0)).map
        (rationalPoints.map BH.centralizer.j)).map (MulAut.conj h).toMonoidHom) =
        (BG.depthTorusFiltration hZG (f 0)).map (rationalPoints.map BG.centralizer.j) := by
    dsimp only [f]
    rw [BH.depthTorusFiltration_ord, BG.depthTorusFiltration_ord]
    exact hOrd
  have hd := (fixedPointMoyPrasad F H hH (L ≃ₐ[K] L) hCyc hcard θ G c hRep hG hCentral
    BG hZG BH hZH ρ hρ emb hEmb h f₀ a hS hA' u hU hRoots hOnto hFibers f hf hf₀ ht x).1
  dsimp only [f] at hd
  rw [BG.depthMoyPrasad_ord, BH.depthMoyPrasad_ord] at hd
  exact hd

end Langlands.Geometry.Building
