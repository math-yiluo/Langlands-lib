import Langlands.Geometry.Building.TameDescent.MoyPrasadDescent
import Langlands.Geometry.Building.TameDescent.WeilRootFibers
import Langlands.Geometry.Building.TameDescent.WeilTorusFiltration
import Langlands.Geometry.Building.TorusFiltration.TameGalois
import Langlands.Geometry.Building.KPMinimalCongruentMoyPrasadProduct
import Langlands.GroupScheme.Rational.TorusCentralizerConjugacy
import Langlands.GroupScheme.Rational.TorusCentralizerFactorization
import Langlands.LocalField.ValuativeInfinite

/-!
# Reduction of tame Moy–Prasad descent to fixed-point descent

`MoyPrasadTameDescentReductionStatement`: KP Proposition 12.8.5 over the maximal unramified
field (`FixedPointMoyPrasadStatement`) implies KP Proposition 12.9.4
(`MoyPrasadTameDescentStatement`). The theorem `moyPrasadTameDescentReduction` proves it by
applying Proposition 12.8.5 to the Weil restriction `R_{L/K}(G_L)` with the action of
`Gal(L/K)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj NNReal ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupScheme Langlands.GroupScheme.GaloisPointComparison
open Langlands.LocalGalois.Separable

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

namespace Langlands.Geometry.Building

/-- **Reduction of KP Proposition 12.9.4 to KP Proposition 12.8.5.** If fixed-point descent of
Moy–Prasad groups and their smooth models holds over `K = F^ur` for finite cyclic groups of
order prime to `p` (`FixedPointMoyPrasadStatement`), then it holds for the Galois group of a
finite tamely ramified extension `L/K` acting on `R_{L/K}(G_L)`
(`MoyPrasadTameDescentStatement`). -/
def MoyPrasadTameDescentReductionStatement : Prop :=
  FixedPointMoyPrasadStatement.{u} → MoyPrasadTameDescentStatement.{u}

namespace MaximalUnramified.BuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  (BG : BuildingData F G) (hZG : IsTorus BG.centralizer.Z)
  (BH : BuildingData F H) (hZH : IsTorus BH.centralizer.Z)
  (c : G ⟶ H) (h : rationalPoints H)

local notation "jG" => rationalPoints.map BG.centralizer.j
local notation "jH" => rationalPoints.map BH.centralizer.j
local notation "conjH" => MulEquiv.toMonoidHom (MulAut.conj h)
local notation "cK" => rationalPoints.map c

/-- An equality of torus preimages at ordinary positive depths gives the equalities
at positive strict depths and at infinity. -/
theorem depthTorusFiltration_comap_eq_of_ord (hc : Function.Injective cK)
    (hOrd : ∀ r : ℝ≥0, 0 < r →
      (((BH.minimalCongruentTorusFiltration hZH r).map jH).map conjH).comap cK =
        (BG.minimalCongruentTorusFiltration hZG r).map jG)
    {d : DepthIndex} (hd : 0 < d) :
    (((BH.depthTorusFiltration hZH d).map jH).map conjH).comap cK =
      (BG.depthTorusFiltration hZG d).map jG := by
  rcases DepthIndex.exists_eq_ord_or_strict_or_top d with ⟨r, rfl⟩ | ⟨r, rfl⟩ | rfl
  · have hr : 0 < r := DepthIndex.ord_lt_ord.mp (by simpa only [DepthIndex.ord_zero] using hd)
    let s : ℝ≥0 := ⟨r, hr.le⟩
    change (((BH.depthTorusFiltration hZH (DepthIndex.ord (s : ℝ))).map jH).map conjH).comap cK =
      (BG.depthTorusFiltration hZG (DepthIndex.ord (s : ℝ))).map jG
    rw [depthTorusFiltration_ord, depthTorusFiltration_ord]
    exact hOrd s hr
  · have hr : 0 ≤ r := DepthIndex.ord_lt_strict.mp (by simpa only [DepthIndex.ord_zero] using hd)
    rw [depthTorusFiltration_strict, depthTorusFiltration_strict]
    simp only [Subgroup.map_iSup]
    let I := {s : ℝ≥0 // r < (s : ℝ)}
    let s₀ : ℝ≥0 := ⟨r + 1, by linarith⟩
    let : Nonempty I := ⟨⟨s₀, by change r < r + 1; linarith⟩⟩
    let U : I → Subgroup (rationalPoints H) := fun s =>
      ((BH.minimalCongruentTorusFiltration hZH s).map jH).map conjH
    let V : I → Subgroup (rationalPoints G) := fun s =>
      (BG.minimalCongruentTorusFiltration hZG s).map jG
    have hU : Antitone U := fun _ _ hab => Subgroup.map_mono
      (Subgroup.map_mono (BH.minimalCongruentTorusFiltration_antitone hZH hab))
    have hV : Antitone V := fun _ _ hab => Subgroup.map_mono
      (BG.minimalCongruentTorusFiltration_antitone hZG hab)
    rw [← iSup_subtype (f := U), ← iSup_subtype (f := V)]
    ext x
    rw [Subgroup.mem_comap, Subgroup.mem_iSup_of_directed hU.directed_le,
      Subgroup.mem_iSup_of_directed hV.directed_le]
    exact exists_congr fun s => show x ∈ (U s).comap cK ↔ x ∈ V s by
      rw [hOrd s (hr.trans_lt s.property)]
  · simp only [depthTorusFiltration_top, Subgroup.map_bot]
    ext x
    change cK x = 1 ↔ x = 1
    rw [← map_one cK, hc.eq_iff]

end MaximalUnramified.BuildingData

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
  (L : IntermediateField (UnramifiedClosure F) (SeparableClosure F))
  [FiniteDimensional (UnramifiedClosure F) L]

local notation "K" => UnramifiedClosure F
local notation "Θ" => L ≃ₐ[K] L

/-- The order of the automorphism group of a tame extension of the maximal
unramified field is prime to the residue characteristic. -/
theorem not_dvd_card_aut_of_tame [IsGalois K L]
    (hL : IsTamelyRamifiedOverUnramifiedClosure F L) :
    ¬ ringChar 𝓀[F] ∣ Nat.card Θ := by
  rw [IsGalois.card_aut_eq_finrank K L]
  exact not_dvd_finrank_of_tame F L hL

private theorem coprime_finrank_fixedField_residue_of_tame
    (hL : IsTamelyRamifiedOverUnramifiedClosure F L) :
    (Module.finrank K L).Coprime (ringChar (IsLocalRing.ResidueField (fixedFieldIntegers F))) := by
  let κ := IsLocalRing.ResidueField (fixedFieldIntegers F)
  let : Algebra 𝓀[F] κ := (residueToFixedField F).toAlgebra
  change (Module.finrank K L).Coprime (ringChar κ)
  rw [← Algebra.ringChar_eq 𝓀[F] κ, Nat.coprime_comm,
    (CharP.prime_ringChar 𝓀[F]).coprime_iff_not_dvd]
  exact not_dvd_finrank_of_tame F L hL

variable (G : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
  [IsAffineHom G.X.hom] [Smooth G.X.hom]

local notation "H" => tameWeilGroup F L G
local notation "evalK" => weilRationalPointsEquiv K L (baseChanged K L G)

/-- A central split torus stays central under the homomorphism to the Weil
restriction characterized by scalar extension on rational points. -/
private theorem weilCentralSplitToriCentral (hG : IsConnectedReductive G)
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
  (BG : MaximalUnramified.BuildingData F G) (hZG : IsTorus BG.centralizer.Z)
  (BH : MaximalUnramified.BuildingData F (tameWeilGroup F L G)) (hZH : IsTorus BH.centralizer.Z)
  (c : G ⟶ tameWeilGroup F L G)
  (hc : ∀ g, weilRationalPointsEquiv (UnramifiedClosure F) L
    (baseChanged (UnramifiedClosure F) L G) (rationalPoints.map c g) =
      rationalExtend (UnramifiedClosure F) L G g)
  (h : rationalPoints (tameWeilGroup F L G)) (f₀ : BG.S ⟶ BH.S)
  (hS : CommGroupScheme.groupHom f₀ ≫ BH.i ≫
    (GroupScheme.innerIso (tameWeilGroup F L G) h).hom = BG.i ≫ c)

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
    (hL : IsTamelyRamifiedOverUnramifiedClosure F L) {r : ℝ≥0} (hr : 0 < r) :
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
    (CommGroupScheme.groupHom f₀) hS (coprime_finrank_fixedField_residue_of_tame F L hL) hr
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

/-- Application of KP Proposition 12.8.5 once the split torus, its roots,
and the ordinary-depth torus preimages have been compared. -/
private theorem weilMoyPrasad_of_comparisons [IsGalois K L]
    (hFixed : FixedPointMoyPrasadStatement.{u})
    (hG : IsConnectedReductive G)
    (hL : IsTamelyRamifiedOverUnramifiedClosure F L)
    (θ : Θ →* Aut H) (c : G ⟶ H) (hRep : IsFixedPointRepresentation θ c)
    (hCentral : IsCentralSplitToriCentral c)
    (BG : MaximalUnramified.BuildingData F G) (hZG : IsTorus BG.centralizer.Z)
    (BH : MaximalUnramified.BuildingData F H) (hZH : IsTorus BH.centralizer.Z)
    (ρ : Θ →* Equiv.Perm BH.ReducedBuilding) (hρ : MaximalUnramified.IsThetaBuildingAction F θ BH ρ)
    (emb : BG.ReducedBuilding → BH.ReducedBuilding)
    (hEmb : MaximalUnramified.IsFixedPointEmbedding BG BH c ρ emb)
    (h : rationalPoints H) (f₀ : BG.S ⟶ BH.S) (a : BG.Apartment →ᵃ[ℝ] BH.Apartment)
    (hS : CommGroupScheme.groupHom f₀ ≫ BH.i ≫ (GroupScheme.innerIso H h).hom = BG.i ≫ c)
    (hA : ∀ y : BG.Apartment, emb (BG.apartmentMap y) = h • BH.apartmentMap (a y))
    (u : Θ → (BH.S ⟶ BH.S))
    (hU : ∀ t : Θ, CommGroupScheme.groupHom (u t) ≫ BH.i ≫ (GroupScheme.innerIso H h).hom =
      BH.i ≫ (GroupScheme.innerIso H h).hom ≫ (θ t).asIso.hom)
    (hRoots : ∀ b ∈ relativeRoots BH.i, f₀ ≫ b ∈ relativeRoots BG.i)
    (hOnto : ∀ a₀ ∈ relativeRoots BG.i, ∃ b ∈ relativeRoots BH.i, f₀ ≫ b = a₀)
    (hFibres : ∀ b ∈ relativeRoots BH.i, ∀ b' ∈ relativeRoots BH.i, f₀ ≫ b = f₀ ≫ b' →
      ∃ t : Θ, b' = u t ≫ b)
    (hOrd : ∀ r : ℝ≥0, 0 < r →
      (((BH.minimalCongruentTorusFiltration hZH r).map (rationalPoints.map BH.centralizer.j)).map
        (MulAut.conj h).toMonoidHom).comap (rationalPoints.map c) =
      (BG.minimalCongruentTorusFiltration hZG r).map (rationalPoints.map BG.centralizer.j))
    (f : characterLattice BG.S → DepthIndex) (hf : KPApartmentData.IsDepthConcave (i := BG.i) f)
    (hf₀ : 0 < f 0) (x : BG.Apartment) :
    let Y := (BH.depthMoyPrasad hZH (a x) (fun b => f (f₀ ≫ b))).map (MulAut.conj h).toMonoidHom
    MaximalUnramified.IsFixedPointDescent F θ c (BG.depthMoyPrasad hZG x f) Y ∧
      ((∀ b ∈ relativeRoots BG.i ∪ {0}, f b ≠ ⊤) →
        MaximalUnramified.HasFixedPointModel F θ c (BG.depthMoyPrasad hZG x f) Y) := by
  have hH : IsConnectedReductive H := isConnectedReductive_weilRestriction K L
    (baseChanged K L G) (isConnectedReductive_baseChanged K L G hG)
  let : Mono c.hom.hom := hRep.1
  have hc : Function.Injective (rationalPoints.map c) := fun _ _ hxy => (cancel_mono c.hom.hom).mp hxy
  exact hFixed F H hH Θ (isCyclic_of_isTamelyRamified F L hL)
    (not_dvd_card_aut_of_tame F L hL) θ G c hRep hG hCentral BG hZG BH hZH ρ hρ emb hEmb
    h f₀ a hS hA u hU hRoots hOnto hFibres f hf hf₀
    (BG.depthTorusFiltration_comap_eq_of_ord hZG BH hZH c h hc hOrd hf₀) x

end WeilComparison

/-- The torus and root comparisons give the hypotheses of KP Proposition 12.8.5
for the Weil restriction used in KP Proposition 12.9.4. -/
theorem moyPrasadTameDescent_of_fixedPointMoyPrasad
    (hFixed : FixedPointMoyPrasadStatement.{u}) : MoyPrasadTameDescentStatement.{u} := by
  intro F _ _ _ _ L _ _ hL G _ hG
  let : Smooth G.X.hom := hG.smooth
  intro θ c hRep hθ hc BG hZG BH hZH ρ hρ emb hEmb h f₀ a hS hA f hf hf₀ x
  let K := UnramifiedClosure F
  let H := tameWeilGroup F L G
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
  exact weilMoyPrasad_of_comparisons F L G hFixed hG hL θ c hRep
    (weilCentralSplitToriCentral F L G hG c hc) BG hZG BH hZH ρ hρ emb hEmb
    h f₀ a hS hA u hU hRoots hOnto hFibers
    (fun r hr => weilBuildingTorusFiltration_comap_eq F L G BG hZG BH hZH c hc h f₀ hS
      hRep.1 hL hr) f hf hf₀ x

/-- KP Proposition 12.8.5 over `F^ur` implies KP Proposition 12.9.4. -/
theorem moyPrasadTameDescentReduction : MoyPrasadTameDescentReductionStatement.{u} :=
  moyPrasadTameDescent_of_fixedPointMoyPrasad

end Langlands.Geometry.Building
