import Langlands.Geometry.Building.KPConcaveMoyPrasadProduct
import Langlands.Geometry.Building.TameDescent.FixedPointConcaveModel
import Langlands.Geometry.Building.TameDescent.FixedPointRootDepth
import Langlands.GroupScheme.Rational.BruhatOppositeCellReduction
import Langlands.GroupScheme.Rational.RelativeTitsNondegeneracy
import Langlands.GroupScheme.Torus.CharacterPullbackAnnihilator

/-! # The sign factors in the fixed-point comparison of Moy–Prasad groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise ValuativeRel
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.GroupScheme.RationalPoint

variable {k : Type u} [Field k]
  {T : CommGroupScheme (Spec (CommRingCat.of k))}
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]

/-- The factors of a fixed point in the opposite-unipotent, Levi, unipotent
product are fixed when the endomorphism fixes the cocharacter. -/
theorem factors_fixed_of_oppositeProduct (i : T.toGrp ⟶ H) (ν : cocharacterLattice T)
    (e : H ⟶ H)
    (he : (CommGroupScheme.groupHom ν ≫ i) ≫ e = CommGroupScheme.groupHom ν ≫ i)
    {m z p : rationalPoints H}
    (hm : m ∈ unipotent (CommGroupScheme.groupHom (-ν) ≫ i))
    (hz : z ∈ levi (CommGroupScheme.groupHom ν ≫ i))
    (hp : p ∈ unipotent (CommGroupScheme.groupHom ν ≫ i))
    (hfix : rationalPoints.map e (m * (z * p)) = m * (z * p)) :
    rationalPoints.map e m = m ∧ rationalPoints.map e z = z ∧ rationalPoints.map e p = p := by
  let χ := CommGroupScheme.groupHom ν ≫ i
  let χm := Dynamic.oppositeCocharacter χ
  let E := rationalPoints.map e
  let : IsAffine H.X.left := isAffine_of_isAffineHom H.X.hom
  rw [groupHom_neg_comp_eq_oppositeCocharacter] at hm
  have hep : χ ≫ e = χ := he
  have hem : χm ≫ e = χm := by
    change (_ ≫ χ) ≫ e = _ ≫ χ
    rw [Category.assoc, he]
  have hm' : E m ∈ unipotent χm := by
    have h := Dynamic.unipotent_le_comap χm e (Over.mk (𝟙 _)) hm
    change E m ∈ unipotent (χm ≫ e) at h
    rwa [hem] at h
  have hz' : E z ∈ levi χ := by
    have h := Dynamic.centralizer_le_comap χ e (Over.mk (𝟙 _)) hz
    change E z ∈ levi (χ ≫ e) at h
    rwa [hep] at h
  have hp' : E p ∈ unipotent χ := by
    have h := Dynamic.unipotent_le_comap χ e (Over.mk (𝟙 _)) hp
    change E p ∈ unipotent (χ ≫ e) at h
    rwa [hep] at h
  have hzp : z * p ∈ parabolic χ :=
    Subgroup.mul_mem _ (levi_le_parabolic χ hz) (unipotent_le_parabolic χ hp)
  have hzp' : E z * E p ∈ parabolic χ :=
    Subgroup.mul_mem _ (levi_le_parabolic χ hz') (unipotent_le_parabolic χ hp')
  let L : unipotent χm × parabolic χ := (⟨E m, hm'⟩, ⟨E z * E p, hzp'⟩)
  let R : unipotent χm × parabolic χ := (⟨m, hm⟩, ⟨z * p, hzp⟩)
  have hmul : E m * (E z * E p) = m * (z * p) := by
    rw [← map_mul, ← map_mul]
    exact hfix
  have hLR : L = R := hasInjectiveOppositeCellMultiplication_of_isAffine i ν
    (Over.mk (𝟙 _)) (a₁ := L) (a₂ := R) hmul
  have hzpEq : E z * E p = z * p := congrArg (fun x => (x.2 : rationalPoints H)) hLR
  obtain ⟨b, -, hb⟩ := existsUnique_levi_mul_unipotent χ hzp
  have hzpp : (E z, E p) = (z, p) :=
    (hb (E z, E p) ⟨hz', hp', hzpEq.symm⟩).trans (hb (z, p) ⟨hz, hp, rfl⟩).symm
  exact ⟨congrArg (fun x => (x.1 : rationalPoints H)) hLR,
    congrArg Prod.fst hzpp, congrArg Prod.snd hzpp⟩

end Langlands.GroupScheme.RationalPoint

namespace Langlands.Geometry.Building.MaximalUnramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F)))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]

/-- Every filtered sign span is contained in the corresponding dynamic
unipotent group of rational points. -/
theorem BuildingData.concaveRootSpan_le_unipotent (B : BuildingData F H)
    (y : B.Apartment) (f : characterLattice B.S → DepthIndex) (ν : cocharacterLattice B.S) :
    B.concaveRootSpan y f (positiveRelativeRoots B.i ν) ≤
      RationalPoint.unipotent (CommGroupScheme.groupHom ν ≫ B.i) := by
  refine iSup_le fun b => le_trans ?_
    (RelativeRoot.subgroup_le_dynamicUnipotent B.i ν b.property.2 (Over.mk (𝟙 _)))
  generalize hs : f b.val.val = d
  induction d using DepthIndex.ind with
  | ord r =>
    rw [KPApartmentData.depthFiltration_ord]
    exact B.apartment.filtration_le_rootGroupPoints y b.val.val r
  | strict r =>
    rw [KPApartmentData.depthFiltration_strict]
    exact B.apartment.filtrationPlus_le_rootGroupPoints y b.val.val r
  | top =>
    rw [KPApartmentData.depthFiltration_top]
    exact bot_le

/-- Given the sign product, it suffices to compare the two sign spans and the
middle torus term to obtain `c⁻¹(Y) ≤ G(K)_{x,f}`. -/
def FixedPointMoyPrasadReverseOfSignsStatement : Prop :=
  DepthMoyPrasadProductStatement.{u} →
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (G H : GroupScheme (Spec (CommRingCat.of (UnramifiedClosure F))))
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (Θ : Type u) [Group Θ] (θ : Θ →* Aut H) (c : G ⟶ H),
    IsFixedPointRepresentation θ c →
    ∀ (BG : BuildingData F G) (hZG : IsTorus BG.centralizer.Z)
      (BH : BuildingData F H) (hZH : IsTorus BH.centralizer.Z)
      (h : rationalPoints H) (q : BG.S ⟶ BH.S),
      CommGroupScheme.groupHom q ≫ BH.i ≫ (H.innerIso h).hom = BG.i ≫ c →
      (∀ b ∈ relativeRoots BH.i, q ≫ b ∈ relativeRoots BG.i) →
    ∀ (x : BG.Apartment) (y : BH.Apartment) (f : characterLattice BG.S → DepthIndex)
      (ν : cocharacterLattice BG.S),
      IsGenericCocharacter BG.i ν → KPApartmentData.IsDepthConcave (i := BG.i) f → 0 < f 0 →
      let φ := fun b : characterLattice BH.S => f (q ≫ b)
      let c₀ := rationalPoints.map (c ≫ (H.innerIso h).inv)
      let T := (BH.depthTorusFiltration hZH (f 0)).map (rationalPoints.map BH.centralizer.j)
      let P := BG.depthMoyPrasad hZG x f
      T.comap c₀ ≤ P →
      (BH.concaveRootSpan y φ (positiveRelativeRoots BH.i (-(ν ≫ q)))).comap c₀ ≤ P →
      (BH.concaveRootSpan y φ (positiveRelativeRoots BH.i (ν ≫ q))).comap c₀ ≤ P →
      ((BH.depthMoyPrasad hZH y φ).map (MulAut.conj h).toMonoidHom).comap
        (rationalPoints.map c) ≤ P

set_option maxHeartbeats 1300000 in
theorem fixedPointMoyPrasadReverseOfSigns : FixedPointMoyPrasadReverseOfSignsStatement.{u} := by
  intro hprod F _ _ _ _ G H _ _ Θ _ θ c hc BG hZG BH hZH h q htor hroots x y f ν hν hf hf0
  let φ := fun b : characterLattice BH.S => f (q ≫ b)
  let I := H.innerIso h
  let j := c ≫ I.inv
  let M := rationalPoints.map j
  let ξ := ν ≫ q
  let T := (BH.depthTorusFiltration hZH (f 0)).map (rationalPoints.map BH.centralizer.j)
  let Uminus := BH.concaveRootSpan y φ (positiveRelativeRoots BH.i (-ξ))
  let Uplus := BH.concaveRootSpan y φ (positiveRelativeRoots BH.i ξ)
  let P := BG.depthMoyPrasad hZG x f
  change T.comap M ≤ P → Uminus.comap M ≤ P → Uplus.comap M ≤ P →
    ((BH.depthMoyPrasad hZH y φ).map (MulAut.conj h).toMonoidHom).comap
      (rationalPoints.map c) ≤ P
  intro hT hUminus hUplus
  rw [comap_map_conj]
  have hξ : IsGenericCocharacter BH.i ξ := by
    intro b hb
    change latticePairing BH.S b (ν ≫ q) ≠ 0
    rw [← characterLattice.pairing_precompose]
    exact hν _ (hroots b hb)
  have hφ0 : φ 0 = f 0 := by
    change f (q ≫ 0) = f 0
    rw [Limits.comp_zero]
  have hset := hprod F H BH hZH y φ ξ hξ (hf.pullback q hroots) (by rwa [hφ0])
  rw [hφ0] at hset
  let E (s : Θ) := I.hom ≫ (θ s).asIso.hom ≫ I.inv
  have hfix (s : Θ) : c ≫ (θ s).asIso.hom = c := by
    apply hom_ext_points
    intro A z
    rw [Grp.comp_hom_hom, ← Category.assoc]
    exact (hc.2 A (z ≫ c.hom.hom)).mp ⟨z, rfl⟩ s
  have hj (s : Θ) : j ≫ E s = j := by
    simp only [j, E, Category.assoc, Iso.inv_hom_id_assoc]
    rw [← Category.assoc c, hfix]
  have hE (s : Θ) : (CommGroupScheme.groupHom ξ ≫ BH.i) ≫ E s =
      CommGroupScheme.groupHom ξ ≫ BH.i := by
    have ht : CommGroupScheme.groupHom q ≫ BH.i = BG.i ≫ j := by
      change CommGroupScheme.groupHom q ≫ BH.i ≫ I.hom = BG.i ≫ c at htor
      have ht' := congrArg (fun z : BG.S.toGrp ⟶ H => z ≫ I.inv) htor
      simpa only [j, Category.assoc, Iso.hom_inv_id, Category.comp_id] using ht'
    have hχ : CommGroupScheme.groupHom ξ ≫ BH.i = CommGroupScheme.groupHom ν ≫ BG.i ≫ j := by
      change (CommGroupScheme.groupHom ν ≫ CommGroupScheme.groupHom q) ≫ BH.i = _
      rw [Category.assoc, ht]
    rw [hχ, Category.assoc, Category.assoc, hj]
  have hlift {z : rationalPoints H} (hz : ∀ s : Θ, rationalPoints.map (E s) z = z) :
      ∃ v : rationalPoints G, M v = z := by
    have hEH (s : Θ) : E s ≫ I.hom = I.hom ≫ (θ s).asIso.hom := by
      simp only [E, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    have hz' (s : Θ) : rationalPoints.map (θ s).asIso.hom (rationalPoints.map I.hom z) =
        rationalPoints.map I.hom z := by
      rw [← rationalPoints.map_comp_apply, ← hEH, rationalPoints.map_comp_apply, hz]
    obtain ⟨v, hv⟩ := (hc.2 _ (rationalPoints.map I.hom z)).mpr hz'
    change rationalPoints.map c v = rationalPoints.map I.hom z at hv
    refine ⟨v, ?_⟩
    change rationalPoints.map (c ≫ I.inv) v = z
    rw [rationalPoints.map_comp_apply, hv, ← rationalPoints.map_comp_apply, Iso.hom_inv_id]
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  have hcinj : Function.Injective M := by
    let : Mono c.hom.hom := hc.1
    have hjI : j ≫ I.hom = c := by simp only [j, Category.assoc, Iso.inv_hom_id, Category.comp_id]
    intro v w h
    have h' := congrArg (rationalPoints.map I.hom) h
    change rationalPoints.map I.hom (rationalPoints.map j v) =
      rationalPoints.map I.hom (rationalPoints.map j w) at h'
    simp only [← rationalPoints.map_comp_apply, hjI] at h'
    exact (cancel_mono c.hom.hom).mp h'
  intro g hg
  change M g ∈ (BH.depthMoyPrasad hZH y φ : Set (rationalPoints H)) at hg
  rw [hset] at hg
  obtain ⟨w, hw, p, hp, hwp⟩ := Set.mem_mul.mp hg
  obtain ⟨m, hm, z, hz, rfl⟩ := Set.mem_mul.mp hw
  have hfactor (s : Θ) : rationalPoints.map (E s) (m * (z * p)) = m * (z * p) := by
    rw [← mul_assoc, hwp, ← rationalPoints.map_comp_apply, hj]
  have hZ : z ∈ RationalPoint.levi (CommGroupScheme.groupHom ξ ≫ BH.i) := by
    obtain ⟨t, -, rfl⟩ := hz
    exact torusCentralizer_le_dynamicCentralizer BH.i (CommGroupScheme.groupHom ξ) _
      (BH.centralizer.isRepresentedBy.2 ▸ ⟨t, rfl⟩)
  have hsplit (s : Θ) := RationalPoint.factors_fixed_of_oppositeProduct BH.i ξ (E s) (hE s)
    (BH.concaveRootSpan_le_unipotent y φ (-ξ) hm) hZ
    (BH.concaveRootSpan_le_unipotent y φ ξ hp) (hfactor s)
  obtain ⟨gminus, hgminus⟩ := hlift (fun s => (hsplit s).1)
  obtain ⟨g₀, hg₀⟩ := hlift (fun s => (hsplit s).2.1)
  obtain ⟨gplus, hgplus⟩ := hlift (fun s => (hsplit s).2.2)
  have hgg : gminus * g₀ * gplus = g := by
    apply hcinj
    rw [map_mul, map_mul, hgminus, hg₀, hgplus, hwp]
  rw [← hgg]
  apply P.mul_mem (P.mul_mem (hUminus _) (hT _)) (hUplus _)
  · rwa [Subgroup.mem_comap, hgminus]
  · rwa [Subgroup.mem_comap, hg₀]
  · rwa [Subgroup.mem_comap, hgplus]

end Langlands.Geometry.Building.MaximalUnramified
