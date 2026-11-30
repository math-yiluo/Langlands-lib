import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockDouble
import Langlands.BruhatTits.IntegralModels.MultipliableRootBlockDoubles

/-! # Closed embeddings of doubled root group models into block models

Let `a` be a relative root over the maximal unramified field `K` with `2a` a relative root, and
let `Q` be valued unitary coordinates of `U_a` with a Heisenberg normal form
(`ValuedUnitaryHeisenbergCoordinates`) such that `Q.coords.IsDoubleRootCentral` (the coordinate
point of a parameter `(u, v)` lies in `U_{2a}(K)` exactly when `u = 0`) and `Q.IsChart` (the
comparison homomorphism `ψ` sends the Weil-restriction point of `(u, v)` to the chart point
`incl(B v + H(u, u)) · sec(A u)` of the normal form). Then for a depth `r ≥ 0`, every
homomorphism over the integers of `K` from a model of `U_{2a}` with integral points
`U_{2a,x,r}` to a smooth model of `U_a` with integral points the block
`U_{a,x,r} U_{2a,x,r}`, extending the inclusion, is a closed immersion
(`isClosedImmersion_of_block`): under these two assumptions the retraction of `U_a` onto
`U_{2a}` adapted to the unitary lattice charts extends over the integers, and the homomorphism
is a section of the extension. Coordinates `Q` with both properties exist
(`exists_valuedUnitaryHeisenbergCoordinates`); together with the block models this proves
`MultipliableRootBlockDoubleExistenceStatement`.
-/

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 4000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.Geometry.Building Langlands.LocalGalois.Separable

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]

omit [IsDomain R] in
/-- Two morphisms from a flat scheme over `R` to a separated one are equal as soon as their base
changes to `K` are equal. -/
theorem eq_of_pullback_map_eq {Y Z : Over (Spec (CommRingCat.of R))} [Flat Y.hom]
    [IsSeparated Z.hom] {α β : Y ⟶ Z}
    (h : (Over.pullback (Spec.algebraMap R K)).map α =
      (Over.pullback (Spec.algebraMap R K)).map β) : α = β := by
  apply hom_ext_of_genericPoints (K := K)
  intro T' x
  let adj := Over.mapPullbackAdj (Spec.algebraMap R K)
  obtain ⟨x', rfl⟩ := (adj.homEquiv _ _).symm.surjective x
  rw [← adj.homEquiv_naturality_right_symm, ← adj.homEquiv_naturality_right_symm, h]

end Langlands.GroupScheme.IntegralModel

namespace Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates

open SU3Root RelativeRoot

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom G.X.hom]
  {B : MaximalUnramified.BuildingData F G} {a : relativeRoots B.i}
  (Q : ValuedUnitaryHeisenbergCoordinates B a)

private local instance : HenselianLocalRing (fixedFieldIntegers F) :=
  fixedFieldIntegersIsHenselian F

private local instance : IsAlgClosed (IsLocalRing.ResidueField (fixedFieldIntegers F)) :=
  (fixedFieldResidueIsAlgClosure F).isAlgClosed

private local instance : IsDiscreteValuationRing (fixedFieldIntegers F) :=
  fixedFieldIntegersIsDVR_of_valuesFromBase F (fixedFieldValuesFromBase F)

/-- Applying `ψ` and then `j_U` to a rational point `w` of `R_{E/K} U_{L/E}` gives the image of
`w` under the coordinate inclusion into `G`. -/
theorem map_ψ_comp_jU (w : rationalPoints Q.coords.weilGroup) :
    rationalPoints.map Q.chartData.ψ w ≫ Q.jU.hom.hom = rationalPoints.map Q.coords.inclusion w := by
  show (w ≫ Q.chartData.ψ.hom.hom) ≫ Q.jU.hom.hom = w ≫ Q.coords.inclusion.hom.hom
  rw [← Q.comp_eq, Grp.comp_hom_hom, Category.assoc]

/-- **The doubled root group is closed in the block.** Assume `Q.coords.IsDoubleRootCentral`
(the coordinate point of a parameter `(u, v)` lies in `U_{2a}(K)` exactly when `u = 0`),
`Q.IsChart` (`ψ` sends the Weil-restriction point of `(u, v)` to the chart point
`incl(B v + H(u, u)) · sec(A u)` of the normal form) and that `2a` is a relative root. Let
`r ≥ 0`, let `q : U → G` and `q₂ : U₂ → G` represent `U_a` and `U_{2a}`, and let `k : U₂ → U`
satisfy `k ≫ q = q₂`. Let `M` be a smooth model of `U` over the integers of `K` whose integral
points have image the block `U_{a,y,r} U_{2a,y,r}` in `G(K)`, and `M₂` a model of `U₂` whose
integral points have image `U_{2a,y,r}`. Then every homomorphism `M₂ → M` extending `k` is a
closed immersion. -/
theorem isClosedImmersion_of_block (hQc : Q.coords.IsDoubleRootCentral) (hQ : Q.IsChart)
    (h2 : 2 • (a : characterLattice B.S) ∈ relativeRoots B.i) (y : B.Apartment) (r : ℝ≥0)
    {U U₂ : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))}
    {q : U ⟶ G} (hq : (subgroup B.i a).IsRepresentedBy q)
    {q₂ : U₂ ⟶ G} (hq₂ : (subgroup B.i (2 • (a : characterLattice B.S))).IsRepresentedBy q₂)
    {k : U₂ ⟶ U} (hk : k ≫ q = q₂)
    (M : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) U)
    (M₂ : IntegralModel (fixedFieldIntegers F) (inertiaFixedField F) U₂) (hM : M.IsSmooth)
    (hMpts : ((M.integralPoints.map (rationalPoints.map q) : Subgroup (rationalPoints G)) :
      Set (rationalPoints G)) = B.apartment.filtrationBlock y (fun _ => (r : ℝ)) a)
    (hM₂pts : ((M₂.integralPoints.map (rationalPoints.map q₂) : Subgroup (rationalPoints G)) :
      Set (rationalPoints G)) = B.apartment.filtration y (2 • (a : characterLattice B.S)) r)
    (φ : M₂.Hom M k) : IsClosedImmersion φ.hom.hom.hom.left := by
  -- The representatives are identified with those of the normal form.
  obtain ⟨eU, heU⟩ : ∃ eU : U ≅ Q.U, eU.hom ≫ Q.jU = q :=
    ⟨hq.isoOfIsRepresentedBy Q.hjU,
      SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp hq Q.hjU⟩
  obtain ⟨e₂, he₂⟩ : ∃ e₂ : U₂ ≅ Q.U₂, e₂.hom ≫ Q.j₂ = q₂ :=
    ⟨hq₂.isoOfIsRepresentedBy Q.hj₂,
      SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp hq₂ Q.hj₂⟩
  let := Q.hjU.1
  let := hq₂.1
  let := hq.1
  have heU' : eU.hom.hom.hom ≫ Q.jU.hom.hom = q.hom.hom := by
    rw [← Grp.comp_hom_hom, heU]
  have he₂inv : e₂.inv.hom.hom ≫ q₂.hom.hom =
      Q.normalForm.inclusion.hom.hom ≫ Q.jU.hom.hom := by
    rw [Q.normalForm.inclusion_comp_hom, ← he₂, Grp.comp_hom_hom, ← Category.assoc,
      ← Grp.comp_hom_hom, e₂.inv_hom_id, Grp.id_hom_hom, Category.id_comp]
  have hkU : k.hom.hom ≫ eU.hom.hom.hom = e₂.hom.hom.hom ≫ Q.normalForm.inclusion.hom.hom := by
    apply (cancel_mono Q.jU.hom.hom).1
    rw [Category.assoc, heU', ← Grp.comp_hom_hom, hk, Category.assoc,
      Q.normalForm.inclusion_comp_hom, ← Grp.comp_hom_hom, he₂]
  -- The retraction `U → U₂`.
  obtain ⟨ρK, hρK⟩ : ∃ ρ : U.X ⟶ U₂.X,
      ρ = eU.hom.hom.hom ≫ Q.retraction ≫ e₂.inv.hom.hom := ⟨_, rfl⟩
  have hkρ : k.hom.hom ≫ ρK = 𝟙 U₂.X := by
    calc k.hom.hom ≫ ρK
        = (k.hom.hom ≫ eU.hom.hom.hom) ≫ Q.retraction ≫ e₂.inv.hom.hom := by
          rw [hρK]
          exact (Category.assoc _ _ _).symm
      _ = (e₂.hom.hom.hom ≫ Q.normalForm.inclusion.hom.hom) ≫ Q.retraction ≫
            e₂.inv.hom.hom :=
          congrArg (fun f => f ≫ Q.retraction ≫ e₂.inv.hom.hom) hkU
      _ = e₂.hom.hom.hom ≫ (Q.normalForm.inclusion.hom.hom ≫ Q.retraction) ≫
            e₂.inv.hom.hom := by
          simp only [Category.assoc]
      _ = e₂.hom.hom.hom ≫ 𝟙 Q.U₂.X ≫ e₂.inv.hom.hom :=
          congrArg (fun f => e₂.hom.hom.hom ≫ f ≫ e₂.inv.hom.hom)
            (Q.normalForm.inclusion_comp_retraction Q.correctionCoeff Q.he Q.he')
      _ = 𝟙 U₂.X := by
          rw [Category.id_comp, ← Grp.comp_hom_hom, e₂.hom_inv_id, Grp.id_hom_hom]
  -- It sends the integral points of `M` to those of `M₂`.
  have hcond : ∀ g ∈ M.integralPoints, (g ≫ ρK : rationalPoints U₂) ∈ M₂.integralPoints := by
    intro g hg
    have hqg : rationalPoints.map q g ∈ B.apartment.filtrationBlock y (fun _ => (r : ℝ)) a :=
      (Set.ext_iff.mp hMpts _).mp (Subgroup.mem_map_of_mem _ hg)
    have hqgA : rationalPoints.map q g ∈ rootGroupPoints B.i (a : characterLattice B.S) :=
      (hq.pointsEquiv (Over.mk (𝟙 _)) g).property
    obtain ⟨w, hwq⟩ : ∃ w : rationalPoints Q.coords.weilGroup,
        rationalPoints.map Q.coords.inclusion w = rationalPoints.map q g :=
      ⟨(Q.coords.isRootSubgroup.pointsEquiv (Over.mk (𝟙 _))).symm ⟨_, hqgA⟩,
        Q.coords.isRootSubgroup.pointsEquiv_symm_comp ⟨_, hqgA⟩⟩
    obtain ⟨p, hpw⟩ : ∃ p : rationalParameters Q.coords.base Q.coords.extension,
        Q.parameterPoint p = w :=
      ⟨Q.coords.pointsEquiv w, Q.coords.pointsEquiv.symm_apply_apply w⟩
    have hgψ : g ≫ eU.hom.hom.hom = rationalPoints.map Q.chartData.ψ w := by
      apply (cancel_mono Q.jU.hom.hom).1
      calc (g ≫ eU.hom.hom.hom) ≫ Q.jU.hom.hom = g ≫ (eU.hom.hom.hom ≫ Q.jU.hom.hom) :=
            Category.assoc _ _ _
        _ = g ≫ q.hom.hom := congrArg (fun f => g ≫ f) heU'
        _ = rationalPoints.map Q.coords.inclusion w := hwq.symm
        _ = rationalPoints.map Q.chartData.ψ w ≫ Q.jU.hom.hom := (Q.map_ψ_comp_jU w).symm
    have hw0 : rationalPoints.map Q.coords.inclusion w ∈
        B.apartment.filtrationBlock y (fun _ => (r : ℝ)) a :=
      Eq.mpr (congrArg (fun z => z ∈ B.apartment.filtrationBlock y (fun _ => (r : ℝ)) a) hwq)
        hqg
    have hret := Q.retraction_mem_filtration hQc hQ h2 y r.2 p
      (Eq.mpr (congrArg (fun z => rationalPoints.map Q.coords.inclusion z ∈
        B.apartment.filtrationBlock y (fun _ => (r : ℝ)) a) hpw) hw0)
    have hret' : ((rationalPoints.map Q.chartData.ψ w ≫ Q.retraction) ≫
        Q.normalForm.inclusion.hom.hom) ≫ Q.jU.hom.hom ∈
          B.apartment.filtration y (2 • (a : characterLattice B.S)) r :=
      Eq.mp (congrArg (fun z => ((rationalPoints.map Q.chartData.ψ z ≫ Q.retraction) ≫
        Q.normalForm.inclusion.hom.hom) ≫ Q.jU.hom.hom ∈
          B.apartment.filtration y (2 • (a : characterLattice B.S)) r) hpw) hret
    have hq₂g : (g ≫ ρK) ≫ q₂.hom.hom =
        ((rationalPoints.map Q.chartData.ψ w ≫ Q.retraction) ≫
          Q.normalForm.inclusion.hom.hom) ≫ Q.jU.hom.hom := by
      calc (g ≫ ρK) ≫ q₂.hom.hom
          = ((g ≫ eU.hom.hom.hom) ≫ Q.retraction) ≫ (e₂.inv.hom.hom ≫ q₂.hom.hom) := by
            rw [hρK]
            simp only [Category.assoc]
        _ = ((rationalPoints.map Q.chartData.ψ w) ≫ Q.retraction) ≫
            (Q.normalForm.inclusion.hom.hom ≫ Q.jU.hom.hom) :=
          congrArg₂ (fun f h => (f ≫ Q.retraction) ≫ h) hgψ he₂inv
        _ = _ := (Category.assoc _ _ _).symm
    have hmem : rationalPoints.map q₂ (g ≫ ρK) ∈
        B.apartment.filtration y (2 • (a : characterLattice B.S)) r := by
      change (g ≫ ρK) ≫ q₂.hom.hom ∈ _
      exact Eq.mpr (congrArg (fun z => z ∈
        B.apartment.filtration y (2 • (a : characterLattice B.S)) r) hq₂g) hret'
    obtain ⟨h, hh, hhq⟩ := (Set.ext_iff.mp hM₂pts _).mpr hmem
    have hh' : h = g ≫ ρK := (cancel_mono q₂.hom.hom).1 hhq
    rw [← hh']
    exact hh
  -- Extend the retraction over the integers.
  obtain ⟨ρO, hρO⟩ := IntegralModel.exists_schemeHom_of_integralPoints M M₂ hM ρK hcond
  have hφ := φ.genericIso_inv_comp
  have hφ' : (Over.pullback (Spec.algebraMap (fixedFieldIntegers F) (inertiaFixedField F))).map
      φ.hom.hom.hom = M₂.genericIso.hom.hom.hom ≫ k.hom.hom ≫ M.genericIso.inv.hom.hom := by
    have h := congrArg (fun f => f.hom.hom) hφ
    simp only [Grp.comp_hom_hom] at h
    rw [← h, ← Category.assoc, ← Grp.comp_hom_hom, M₂.genericIso.hom_inv_id, Grp.id_hom_hom,
      Category.id_comp]
    rfl
  have hcalc : (M₂.genericIso.hom.hom.hom ≫ k.hom.hom ≫ M.genericIso.inv.hom.hom) ≫
      M.genericIso.hom.hom.hom ≫ ρK ≫ M₂.genericIso.inv.hom.hom = 𝟙 _ := by
    simp only [Category.assoc]
    rw [← Category.assoc M.genericIso.inv.hom.hom, ← Grp.comp_hom_hom, Iso.inv_hom_id,
      Grp.id_hom_hom, Category.id_comp, ← Category.assoc k.hom.hom, hkρ, Category.id_comp,
      ← Grp.comp_hom_hom, Iso.hom_inv_id, Grp.id_hom_hom]
  have hgen : (Over.pullback (Spec.algebraMap (fixedFieldIntegers F) (inertiaFixedField F))).map
      (φ.hom.hom.hom ≫ ρO) =
      (Over.pullback (Spec.algebraMap (fixedFieldIntegers F) (inertiaFixedField F))).map
        (𝟙 M₂.group.X) :=
    (CategoryTheory.Functor.map_comp _ _ _).trans
      ((congrArg₂ (fun f g => f ≫ g) hφ' hρO).trans
        (hcalc.trans (CategoryTheory.Functor.map_id
          (Over.pullback (Spec.algebraMap (fixedFieldIntegers F) (inertiaFixedField F)))
          M₂.group.X).symm))
  have hcomp : φ.hom.hom.hom ≫ ρO = 𝟙 M₂.group.X :=
    IntegralModel.eq_of_pullback_map_eq (K := inertiaFixedField F) hgen
  -- A section of an affine morphism is a closed immersion.
  have hleft : φ.hom.hom.hom.left ≫ ρO.left = 𝟙 M₂.group.X.left := by
    rw [← Over.comp_left, hcomp, Over.id_left]
  have : IsClosedImmersion (φ.hom.hom.hom.left ≫ ρO.left) := by
    rw [hleft]
    infer_instance
  have : IsAffine M.group.X.left := isAffine_of_isAffineHom M.group.X.hom
  have : IsAffine M₂.group.X.left := isAffine_of_isAffineHom M₂.group.X.hom
  exact IsClosedImmersion.of_comp φ.hom.hom.hom.left ρO.left

end Langlands.Geometry.Building.ValuedUnitaryHeisenbergCoordinates

namespace Langlands.BruhatTits.IntegralModels

open Langlands.GroupScheme.RelativeRoot

/-- **Closed embeddings of doubled root group models.** The block model of `U_a` and the
root-depth model of `U_{2a}` at depth `r`, with the homomorphism between them extending the
inclusion, satisfy `MultipliableRootBlockDoubleExistenceStatement`. -/
theorem multipliableRootBlockDoubleExistence :
    MultipliableRootBlockDoubleExistenceStatement.{u} := by
  intro F _ _ _ _ G _ C x a h2 U _ q hq U₂ _ q₂ hq₂ k hk r
  obtain ⟨Q, hQc, hQ⟩ := exists_valuedUnitaryHeisenbergCoordinates C a h2
  obtain ⟨M, hM, -, hMpts, -⟩ := Q.coords.exists_blockModel hQc h2
    (MaximalUnramified.valuationSubring_eq F) x q hq r
  have hG := C.isConnectedReductive
  have hi := C.isMaximalSplitTorus
  have : Smooth G.X.hom := hG.smooth
  have hhigh : ∀ n : ℕ, 3 ≤ n → n • (a : characterLattice C.S) ∉ relativeRoots C.i :=
    fun _ hn => (relativeRootSystem _ G hG C.S C.i hi).nsmul_not_mem_of_three_le a.property hn
  obtain ⟨M₂, hM₂, -, hM₂pts, -⟩ := exists_unramifiedRootModel_congruence_of_noHigherRoots C x
    ⟨2 • (a : characterLattice C.S), h2⟩ (hasNoHigherRoots_two_nsmul hhigh) q₂ hq₂ (r : ℝ)
  have hM₂set : ((M₂.integralPoints.map (rationalPoints.map q₂) : Subgroup (rationalPoints G)) :
      Set (rationalPoints G)) = C.apartment.filtration x (2 • (a : characterLattice C.S)) r :=
    congrArg SetLike.coe hM₂pts
  -- The homomorphism `M₂ → M` extending `k`.
  have hkpts : ∀ g ∈ M₂.integralPoints, rationalPoints.map k g ∈ M.integralPoints := by
    intro g hg
    let := hq.1
    have hqk : rationalPoints.map q (rationalPoints.map k g) = rationalPoints.map q₂ g := by
      rw [← hk]
      simp only [rationalPoints.map_apply, Grp.comp_hom_hom, Category.assoc]
    have h2g : rationalPoints.map q₂ g ∈ C.apartment.filtration x (2 • (a : characterLattice C.S)) r :=
      (Set.ext_iff.mp hM₂set _).mp (Subgroup.mem_map_of_mem _ hg)
    have hblock : rationalPoints.map q₂ g ∈ C.apartment.filtrationBlock x (fun _ => (r : ℝ)) a := by
      rw [KPApartmentData.mem_filtrationBlock,
        C.apartment.doubleFiltration_of_mem x (a : characterLattice C.S) _ h2]
      exact ⟨1, Subgroup.one_mem _, _, h2g, one_mul _⟩
    obtain ⟨h, hh, hhq⟩ := (Set.ext_iff.mp hMpts
      (rationalPoints.map q (rationalPoints.map k g))).mpr (by rw [hqk]; exact hblock)
    have hh' : h = rationalPoints.map k g := (cancel_mono q.hom.hom).1 hhq
    rw [← hh']
    exact hh
  obtain ⟨φ⟩ := IntegralModel.fixedField_hasSmoothHomExtension IntegralModel.smoothHomExtension F
    U₂ U k M₂ M hM₂ hkpts
  exact ⟨M, M₂, φ, hM, hM₂, hMpts, hM₂set,
    Q.isClosedImmersion_of_block hQc hQ h2 x r hq hq₂ hk M M₂ hM hMpts hM₂set φ⟩

end Langlands.BruhatTits.IntegralModels
