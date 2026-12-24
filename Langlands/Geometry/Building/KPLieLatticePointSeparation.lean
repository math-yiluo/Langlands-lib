import Langlands.Geometry.Building.KPLieFiltrationOnBuilding
import Langlands.Geometry.Building.KPMoyPrasadLieLattices
import Langlands.Geometry.Building.KPMoyPrasadIsomorphismProof
import Langlands.Geometry.Building.MoyPrasadRootBlockLieCoordinates
import Langlands.Geometry.Building.RootGroupPointLie
import Langlands.Geometry.Building.RootModelUnramifiedLattice
import Langlands.Geometry.Building.MultipliableRootBlockLie
import Langlands.Geometry.Building.MultipliableRootChartLie
import Langlands.Geometry.Building.MultipliableRootAdaptedChart
import Langlands.Geometry.Building.KPUnramifiedRootFiberOneStabilizerProof
import Langlands.Geometry.Building.ParahoricNonnegativeRootGenerators
import Langlands.GroupScheme.Rational.RootFactorPairExistenceReduction
import Langlands.Geometry.Building.ChamberExchange

/-!
# Moy–Prasad Lie lattices separate the points of an apartment

Let `L = P.lieFiltrationData hZ hU hOrder hP` be the Moy–Prasad Lie lattices
`𝔤_{x,r} = Lie(𝒢_{x,r})` (Kaletha–Prasad, *Bruhat–Tits theory: a new approach*,
§13.3) of a datum `P` whose apartment axioms hold. This file proves
`eq_of_lieFiltrationReal_eq`: two points `x, x'` of the apartment with
`𝔤_{x,q} = 𝔤_{x',q}` for every positive rational `q` are equal.

The proof goes through the root filtrations `U_{b,x,r}` of the apartment:

* **Root blocks.** `LieFiltrationData.rootBlockLie_eq_of_lieFiltration_eq`: the
  lattice `𝔤_{x,t}` determines its root block `u_{a,x,t} + u_{2a,x,t}` for every
  indivisible root `a`. An element of `𝔤_{x,t}` whose image lies in the weight
  spaces of `a` and `2a` already lies in this block
  (`LieFiltrationData.mem_rootBlockLie_of_mem_lieFiltration`). This follows from
  the decomposition of `𝔤_{x,t}` into the centralizer part and the root blocks and
  from the independence of distinct weight spaces.
* **Roots whose double is not a root.** The block is `u_{a,x,t}`, which is the
  image of `U_{a,x,t}` under the point-to-Lie map of the root group
  (`coe_rootLie_eq_image`). That map is injective on `U_a(F)`, so equal lattices
  give equal filtrations (`filtration_eq_of_rootLie_eq_of_double_not_mem`).
* **Multipliable roots.** At positive depth the block determines the filtration
  `U_{2a,x,t}` of the double root (`filtration_double_eq_of_rootBlockLie_eq`).
* **Separation.** If `U_{b,y,q} = U_{b,y',q}` for all positive rational `q`, then
  `b(y' - y) = 0` (`rootForm_vsub_eq_zero_of_filtration_eq`). Otherwise take an
  affine root `θ` with gradient `b` and `θ(y) ≥ 0`, and an element of `U_θ` not in
  `U_{θ+}`, so of valuation exactly `θ(y)` at `y`. It would lie in `U_{b,y',q}` but
  not in `U_{b,y,q}` for a rational `q` strictly between `θ(y)` and
  `θ(y) + b(y' - y)`. Two points on which
  all relative roots agree are equal (`eq_of_rootForm_vsub_eq_zero`). For a
  multipliable root `a` the double root `2a` is used, and
  `(2a)(x' - x) = 2 a(x' - x)`.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Geometry.Building

namespace ParahoricBuildingData

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {P : ParahoricBuildingData G}

namespace LieFiltrationData

open MoyPrasadIsomorphism

/-- An element of `𝔤_{x,t}` whose image in the Lie algebra lies in the sum of the
weight spaces of an indivisible root `a` and of `2a` lies in the root block
`u_{a,x,t} + u_{2a,x,t}`. -/
theorem mem_rootBlockLie_of_mem_lieFiltration (hP : P.SatisfiesApartmentAxioms)
    (L : P.LieFiltrationData) (x : P.Apartment) {a : characterLattice P.S}
    (ha : a ∈ RelativeRoot.indivisibleRoots P.i) (t : NNReal) {X : GenericLie 𝒪[F] G}
    (hX : X ∈ L.lieFiltration x t)
    (hXa : GenericLie.equiv 𝒪[F] G X ∈
      ⨆ χ ∈ ({a, 2 • a} : Set (characterLattice P.S)), weightSpace P.i χ) :
    X ∈ L.rootBlockLie x ⟨a, ha.1⟩ t := by
  classical
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hT : IsSplitTorus P.S.toGrp := P.isMaximalSplitTorus.isSplitSubtorus.1
  obtain ⟨ν, hν, hpos⟩ := RelativeRoot.exists_genericCocharacter_pairing_pos P.i hT
    (mem_relativeRoots.1 ha.1).1
  have hfin (v : cocharacterLattice P.S) :
      (RelativeRoot.indivisiblePositiveRoots P.i v).Finite :=
    (P.isMaximalSplitTorus.1.1.finite_relativeRoots P.i).subset (fun _ ha => ha.1.1)
  obtain ⟨nneg, eneg, hrneg⟩ := (hfin (-ν)).fin_embedding
  obtain ⟨npos, epos, hrpos⟩ := (hfin ν).fin_embedding
  have hn' (j : Fin nneg) : eneg j ∈ RelativeRoot.indivisiblePositiveRoots P.i (-ν) :=
    hrneg ▸ Set.mem_range_self j
  have hp' (j : Fin npos) : epos j ∈ RelativeRoot.indivisiblePositiveRoots P.i ν :=
    hrpos ▸ Set.mem_range_self j
  have hn (j : Fin nneg) : eneg j ∈ relativeRoots P.i := (hn' j).1.1
  have hp (j : Fin npos) : epos j ∈ relativeRoots P.i := (hp' j).1.1
  have haν : a ∈ RelativeRoot.indivisiblePositiveRoots P.i ν := ⟨ha, hpos⟩
  rw [← hrpos] at haν
  obtain ⟨j₀, rfl⟩ := haν
  obtain ⟨wn, y, wp, hwn, -, hwp, hsum⟩ := exists_sum_eq_of_mem_lieFiltration L x hn hp
    (fun b hb => exists_eq_or_double_of_mem_relativeRoots hP hν hrneg hrpos hb) t hX
  let E := GenericLie.equiv 𝒪[F] G
  let wp' : Fin npos → GenericLie 𝒪[F] G := wp - Pi.single j₀ X
  have hwp' : ∀ j, E (wp' j) ∈
      ⨆ χ ∈ ({epos j, 2 • epos j} : Set (characterLattice P.S)), weightSpace P.i χ := by
    intro j
    by_cases hj : j = j₀
    · subst hj
      simp only [wp', Pi.sub_apply, Pi.single_eq_same, map_sub]
      exact sub_mem (rootBlockLie_mem_pairWeightSpace hP hν L x (hp j) t (hwp j)) hXa
    · simp only [wp', Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
      exact rootBlockLie_mem_pairWeightSpace hP hν L x (hp j) t (hwp j)
  have hsum0 : ∑ j, E (wn j) + E (GenericLie.map 𝒪[F] P.centralizer.j y) +
      ∑ j, E (wp' j) = 0 := by
    rw [← map_sum, ← map_sum, ← map_add, ← map_add]
    have : ∑ j, wp' j = ∑ j, wp j - X := by
      simp only [wp', Pi.sub_apply, Finset.sum_sub_distrib, Finset.sum_pi_single',
        Finset.mem_univ, ite_true]
    rw [this, ← add_sub_assoc, hsum, sub_self, map_zero]
  obtain ⟨-, -, h0⟩ := eq_zero_of_sum_pairWeightSpace_eq_zero hP hν eneg.injective hrneg
    epos.injective hrpos (fun j => rootBlockLie_mem_pairWeightSpace hP hν L x (hn j) t (hwn j))
    (equiv_map_centralizer_mem_weightSpace_zero y) hwp' hsum0
  have hX' : wp j₀ = X := by
    have h := (LinearEquiv.map_eq_zero_iff E).1 (h0 j₀)
    simp only [wp', Pi.sub_apply, Pi.single_eq_same] at h
    exact sub_eq_zero.1 h
  rw [← hX']
  exact hwp j₀

/-- Two apartment points with the same lattice `𝔤_{x,t}` have the same root block
`u_{a,x,t} + u_{2a,x,t}` for every indivisible root `a`. -/
theorem rootBlockLie_eq_of_lieFiltration_eq (hP : P.SatisfiesApartmentAxioms)
    (L : P.LieFiltrationData) {x x' : P.Apartment} {t : NNReal}
    (h : L.lieFiltration x t = L.lieFiltration x' t) {a : characterLattice P.S}
    (ha : a ∈ RelativeRoot.indivisibleRoots P.i) :
    L.rootBlockLie x ⟨a, ha.1⟩ t = L.rootBlockLie x' ⟨a, ha.1⟩ t := by
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ := P.isMaximalSplitTorus.isSplitSubtorus.1.exists_genericCocharacter P.i
  have key : ∀ {y y' : P.Apartment}, L.lieFiltration y t = L.lieFiltration y' t →
      L.rootBlockLie y ⟨a, ha.1⟩ t ≤ L.rootBlockLie y' ⟨a, ha.1⟩ t := by
    intro y y' hyy X hX
    have hX' : X ∈ L.lieFiltration y' t := hyy ▸ rootBlockLie_le_lieFiltration L y _ t hX
    exact L.mem_rootBlockLie_of_mem_lieFiltration hP y' ha t hX'
      (rootBlockLie_mem_pairWeightSpace hP hν L y ha.1 t hX)
  exact le_antisymm (key h) (key h.symm)

end LieFiltrationData

/-! ### Roots whose double is not a root -/

/-- Let `a` be a root with `2a` not a root, and let `θ : G(F) → Lie(G)` be additive on
`U_a(F)` and carry every affine root group `U_ψ` with gradient `a` onto the lattice
`L.affineRootLie ψ`. Then the root lattice `u_{a,x,t}` is the image `θ(U_{a,x,t})`. -/
theorem coe_rootLie_eq_image (L : P.LieFiltrationData) (x : P.Apartment)
    (α : relativeRoots P.i) (h2a : 2 • α.1 ∉ relativeRoots P.i)
    (θ : rationalPoints G → GenericLie 𝒪[F] G)
    (hadd : ∀ g ∈ rootGroupPoints P.i α.1, ∀ h ∈ rootGroupPoints P.i α.1,
      θ (g * h) = θ g + θ h)
    (hlie : ∀ ψ : P.affineRoots, ψ.1.linear = rootForm P.i α →
      (L.affineRootLie ψ : Set (GenericLie 𝒪[F] G)) = θ '' (P.affineRootGroup α ψ.1))
    (t : NNReal) :
    (L.rootLie x α t : Set (GenericLie 𝒪[F] G)) = θ '' (P.filtration x α t) := by
  have hθ1 : θ 1 = 0 := by
    have h := hadd 1 (rootGroupPoints P.i α.1).one_mem 1 (rootGroupPoints P.i α.1).one_mem
    rw [mul_one] at h
    have : θ 1 + θ 1 = θ 1 + 0 := by rw [← h, add_zero]
    exact add_left_cancel this
  let image : AddSubgroup (GenericLie 𝒪[F] G) :=
    { carrier := θ '' (P.filtration x α t)
      zero_mem' := ⟨1, (P.filtration x α t).one_mem, hθ1⟩
      add_mem' := by
        rintro _ _ ⟨g, hg, rfl⟩ ⟨h, hh, rfl⟩
        exact ⟨g * h, (P.filtration x α t).mul_mem hg hh,
          hadd g (KPApartmentData.mem_filtration.1 hg).1 h (KPApartmentData.mem_filtration.1 hh).1⟩
      neg_mem' := by
        rintro _ ⟨g, hg, rfl⟩
        refine ⟨g⁻¹, (P.filtration x α t).inv_mem hg, ?_⟩
        have hgU := (KPApartmentData.mem_filtration.1 hg).1
        have h := hadd g⁻¹ ((rootGroupPoints P.i α.1).inv_mem hgU) g hgU
        rw [inv_mul_cancel, hθ1] at h
        exact eq_neg_of_add_eq_zero_left h.symm }
  apply Set.Subset.antisymm
  · intro X hX
    change X ∈ ⨆ (ψ : P.affineRoots) (_ : ψ.1.linear = rootForm P.i α)
      (_ : ((t : NNReal) : ℝ) ≤ ψ.1 x), L.affineRootLie ψ at hX
    change X ∈ image
    refine Submodule.iSup_induction _ (motive := fun X => X ∈ image) hX
      (fun ψ Y hY => ?_) image.zero_mem (fun _ _ => image.add_mem)
    refine Submodule.iSup_induction _ (motive := fun X => X ∈ image) hY
      (fun hψ Z hZ => ?_) image.zero_mem (fun _ _ => image.add_mem)
    refine Submodule.iSup_induction _ (motive := fun X => X ∈ image) hZ
      (fun ht W hW => ?_) image.zero_mem (fun _ _ => image.add_mem)
    have hW' : W ∈ (L.affineRootLie ψ : Set (GenericLie 𝒪[F] G)) := hW
    rw [hlie ψ hψ] at hW'
    obtain ⟨g, hg, rfl⟩ := hW'
    refine ⟨g, ?_, rfl⟩
    have hg' : g ∈ P.apartment.affineRootGroup α ψ.1 := hg
    rw [KPApartmentData.affineRootGroup_eq_filtration hψ x] at hg'
    exact P.apartment.filtration_antitone x α ht hg'
  · rintro _ ⟨g, hg, rfl⟩
    by_cases hg1 : g = 1
    · rw [hg1, hθ1]
      exact (L.rootLie x α t).zero_mem
    obtain ⟨ψ, hψ, ht, hgψ⟩ := P.exists_affineRoot_of_mem_filtration x α h2a hg hg1
    have hmem : θ g ∈ (L.affineRootLie ψ : Set (GenericLie 𝒪[F] G)) := by
      rw [hlie ψ hψ]
      exact ⟨g, hgψ, rfl⟩
    exact L.affineRootLie_le_rootLie ψ hψ ht hmem

/-- Under the hypotheses of `coe_rootLie_eq_image`, and if `θ` is also injective on
`U_a(F)`, two apartment points with the same root lattice `u_{a,x,t}` have the same
filtration `U_{a,x,t}`. -/
theorem filtration_eq_of_rootLie_eq (L : P.LieFiltrationData) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∉ relativeRoots P.i)
    (θ : rationalPoints G → GenericLie 𝒪[F] G)
    (hadd : ∀ g ∈ rootGroupPoints P.i α.1, ∀ h ∈ rootGroupPoints P.i α.1,
      θ (g * h) = θ g + θ h)
    (hinj : Set.InjOn θ (rootGroupPoints P.i α.1))
    (hlie : ∀ ψ : P.affineRoots, ψ.1.linear = rootForm P.i α →
      (L.affineRootLie ψ : Set (GenericLie 𝒪[F] G)) = θ '' (P.affineRootGroup α ψ.1))
    {x x' : P.Apartment} {t : NNReal} (h : L.rootLie x α t = L.rootLie x' α t) :
    P.filtration x α t = P.filtration x' α t := by
  have h1 := coe_rootLie_eq_image L x α h2a θ hadd hlie t
  have h2 := coe_rootLie_eq_image L x' α h2a θ hadd hlie t
  rw [h] at h1
  exact SetLike.coe_injective ((hinj.image_eq_image_iff
    (fun g hg => (KPApartmentData.mem_filtration.1 hg).1)
    (fun g hg => (KPApartmentData.mem_filtration.1 hg).1)).1 (h1.symm.trans h2))

/-- For the Moy–Prasad lattices and a root `a` with `2a` not a root, two apartment
points with the same root lattice `u_{a,x,t}` have the same filtration `U_{a,x,t}`.
The map `θ` is the point-to-Lie map `P.rootPointLie` of the root group. -/
theorem filtration_eq_of_rootLie_eq_of_double_not_mem (hZ : CentralizerModelStatement.{u})
    (hU : AffineRootGroupModelStatement.{u}) (hOrder : MinimalCongruentOrderStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∉ relativeRoots P.i) {x x' : P.Apartment} {t : NNReal}
    (h : (P.lieFiltrationData hZ hU hOrder hP).rootLie x α t =
      (P.lieFiltrationData hZ hU hOrder hP).rootLie x' α t) :
    P.filtration x α t = P.filtration x' α t := by
  have hhigh := P.hasNoHigherRoots_of_double_not_mem α h2a
  refine filtration_eq_of_rootLie_eq _ α h2a (P.rootPointLie α hhigh)
    (fun g hg h hh => P.rootPointLie_mul α hhigh hg hh) (P.rootPointLie_injOn α hhigh)
    (fun ψ hψ => ?_) h
  obtain rfl : α = P.affineRootDerivative ψ := P.eq_affineRootDerivative ψ hψ
  exact P.affineRootModelLie_eq_image hU hP ψ hhigh
    (P.rootModelLieImage_of_oneStabilizer hU hP unramifiedRootFiberOneStabilizer ψ hhigh)

/-! ### Multipliable roots -/

/-- For the Moy–Prasad lattices, a root `a` with `2a` a root, and a positive depth
`t`, two apartment points with the same root block `u_{a,x,t} + u_{2a,x,t}` have the
same filtration `U_{2a,x,t}` of the double root. -/
theorem filtration_double_eq_of_rootBlockLie_eq (hZ : CentralizerModelStatement.{u})
    (hU : AffineRootGroupModelStatement.{u}) (hOrder : MinimalCongruentOrderStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) (α : relativeRoots P.i)
    (h2a : 2 • α.1 ∈ relativeRoots P.i) {x x' : P.Apartment} {t : NNReal} (ht : 0 < t)
    (h : (P.lieFiltrationData hZ hU hOrder hP).rootBlockLie x α t =
      (P.lieFiltrationData hZ hU hOrder hP).rootBlockLie x' α t) :
    P.filtration x (2 • α.1) t = P.filtration x' (2 • α.1) t := by
  obtain ⟨θV, hθ, hmult⟩ := multipliableRootModelLieImageStatement_of_adaptedChart
    (multipliableRootAdaptedChart unramifiedRootFiberOneStabilizer) F G P hU hP α h2a
  have key : ∀ {y y' : P.Apartment},
      (P.lieFiltrationData hZ hU hOrder hP).rootBlockLie y α t =
        (P.lieFiltrationData hZ hU hOrder hP).rootBlockLie y' α t →
      P.filtration y (2 • α.1) t ≤ P.filtration y' (2 • α.1) t := by
    intro y y' hyy w hw
    have hmem : θV 1 + P.doubleRootPointLie hP α h2a w ∈
        (P.lieFiltrationData hZ hU hOrder hP).rootBlockLie y α t :=
      (P.mem_rootBlockLie_iff unramifiedRootFiberOneStabilizer hZ hU hOrder hP y α h2a θV hθ
        hmult t ht _).2 ⟨1, (P.filtration y α.1 t).one_mem, w, hw, rfl⟩
    rw [hyy] at hmem
    obtain ⟨g', hg', w', hw', heq⟩ :=
      (P.mem_rootBlockLie_iff unramifiedRootFiberOneStabilizer hZ hU hOrder hP y' α h2a θV hθ
        hmult t ht _).1 hmem
    have hwU : w ∈ rootGroupPoints P.i (2 • α.1) := (KPApartmentData.mem_filtration.1 hw).1
    have hw'U : w' ∈ rootGroupPoints P.i (2 • α.1) := (KPApartmentData.mem_filtration.1 hw').1
    have hg'U : g' ∈ rootGroupPoints P.i α.1 := (KPApartmentData.mem_filtration.1 hg').1
    have hd : w' * w⁻¹ ∈ rootGroupPoints P.i (2 • α.1) :=
      (rootGroupPoints P.i (2 • α.1)).mul_mem hw'U ((rootGroupPoints P.i (2 • α.1)).inv_mem hwU)
    have hsplit : P.doubleRootPointLie hP α h2a w' =
        P.doubleRootPointLie hP α h2a (w' * w⁻¹) + P.doubleRootPointLie hP α h2a w := by
      rw [← P.doubleRootPointLie_mul hP α h2a hd hwU, inv_mul_cancel_right]
    rw [hθ.map_one, zero_add, hsplit, ← add_assoc] at heq
    have h0 : θV g' + P.doubleRootPointLie hP α h2a (w' * w⁻¹) = 0 := add_eq_right.1 heq
    have h1 := P.eq_one_of_doubleRootPointLie_eq_zero hP α h2a hd (hθ.disjoint hg'U hd h0)
    rw [mul_inv_eq_one] at h1
    rw [← h1]
    exact hw'
  exact le_antisymm (key h) (key h.symm)

/-! ### Separation of apartment points by the root filtrations -/

/-- If `U_{b,y,q} = U_{b,y',q}` for every positive rational `q`, then
`b(y' - y) ≤ 0`. -/
theorem rootForm_vsub_le_of_filtration_eq (hP : P.SatisfiesApartmentAxioms)
    (β : relativeRoots P.i) {y y' : P.Apartment}
    (h : ∀ q : ℚ, 0 < q → P.filtration y β.1 (q : ℝ) = P.filtration y' β.1 (q : ℝ)) :
    rootForm P.i β (y' -ᵥ y) ≤ 0 := by
  by_contra hc
  push Not at hc
  have hder : rootForm P.i β ∈
      AffineRootSystem.derivativeRoots P.apartment.extendedAffineRoots := by
    rw [hP.derivativeRoots_extendedAffineRoots]
    exact ⟨β, rfl⟩
  obtain ⟨ψ, hψ, hψlin⟩ := hder
  obtain ⟨θ, hθ, hθlin, hθy⟩ := hP.isAffineRootSystem_extendedAffineRoots.exists_le_apply hψ y 0
  obtain ⟨α', hα'lin, hne⟩ := hθ
  have hα' : α' = β := by
    have hT := P.isMaximalSplitTorus.isSplitSubtorus.1
    apply Subtype.ext
    apply Langlands.Geometry.Building.eval_injective hT
    apply LinearMap.ext
    intro v
    exact congrArg (fun f : TranslationSpace P.i →ₗ[ℝ] ℝ => f (Submodule.Quotient.mk v))
      (hα'lin.symm.trans (hθlin.trans hψlin))
  subst hα'
  obtain ⟨g, hg, hg'⟩ :=
    IsConcreteLE.exists_of_lt (lt_of_le_of_ne (P.apartment.affineRootGroupPlus_le _ θ) hne)
  rw [KPApartmentData.mem_affineRootGroup_iff hα'lin y] at hg
  rw [KPApartmentData.mem_affineRootGroupPlus_iff hα'lin y] at hg'
  have hval : y.val α' g = ((θ y : ℝ) : WithTop ℝ) :=
    le_antisymm (not_lt.1 fun h => hg' ⟨hg.1, h⟩) hg.2
  obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn
    (show θ y < θ y + rootForm P.i α' (y' -ᵥ y) by linarith)
  have hq0 : (0 : ℚ) < q := by exact_mod_cast hθy.trans_lt hq1
  have hvadd := KPApartmentData.filtration_vadd y (y' -ᵥ y) α' (q : ℝ)
  rw [vsub_vadd] at hvadd
  have hmem : g ∈ P.filtration y' α'.1 (q : ℝ) := by
    change g ∈ P.apartment.filtration y' α' (q : ℝ)
    rw [hvadd]
    refine KPApartmentData.mem_filtration.2 ⟨hg.1, ?_⟩
    rw [hval]
    exact WithTop.coe_le_coe.2 (by linarith)
  rw [← h q hq0] at hmem
  obtain ⟨-, hle⟩ := KPApartmentData.mem_filtration.1 hmem
  rw [hval] at hle
  have := WithTop.coe_le_coe.1 hle
  linarith

/-- If `U_{b,x,q} = U_{b,x',q}` for every positive rational `q`, then
`b(x' - x) = 0`. -/
theorem rootForm_vsub_eq_zero_of_filtration_eq (hP : P.SatisfiesApartmentAxioms)
    (β : relativeRoots P.i) {x x' : P.Apartment}
    (h : ∀ q : ℚ, 0 < q → P.filtration x β.1 (q : ℝ) = P.filtration x' β.1 (q : ℝ)) :
    rootForm P.i β (x' -ᵥ x) = 0 := by
  have h1 := rootForm_vsub_le_of_filtration_eq hP β h
  have h2 := rootForm_vsub_le_of_filtration_eq hP β (fun q hq => (h q hq).symm)
  rw [← neg_vsub_eq_vsub_rev x' x, map_neg] at h2
  linarith

/-- Two apartment points on whose difference every relative root vanishes are equal:
the translation space of the apartment is the quotient by the common kernel of the
roots. -/
theorem eq_of_rootForm_vsub_eq_zero {x x' : P.Apartment}
    (h : ∀ β : relativeRoots P.i, rootForm P.i β (x' -ᵥ x) = 0) : x = x' := by
  obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective (rootAnnihilator P.i) (x' -ᵥ x)
  have hw0 : w ∈ rootAnnihilator P.i := mem_rootAnnihilator.2 fun a ha => by
    have := h ⟨a, ha⟩
    rwa [← hw, rootForm_mk] at this
  have : x' -ᵥ x = 0 := by
    rw [← hw]
    exact (Submodule.Quotient.mk_eq_zero _).2 hw0
  exact (vsub_eq_zero_iff_eq.1 this).symm

/-! ### Lattices determine apartment points -/

/-- **Lattices determine apartment points.** Two points `x, x'` of the apartment whose
Moy–Prasad lattices `𝔤_{x,q}` and `𝔤_{x',q}` agree at every positive rational depth
`q` are equal. -/
theorem eq_of_lieFiltrationReal_eq (hZ : CentralizerModelStatement.{u})
    (hU : AffineRootGroupModelStatement.{u}) (hOrder : MinimalCongruentOrderStatement.{u})
    (hP : P.SatisfiesApartmentAxioms) {x x' : P.Apartment}
    (h : ∀ q : ℚ, 0 < q → (P.lieFiltrationData hZ hU hOrder hP).lieFiltrationReal x q =
      (P.lieFiltrationData hZ hU hOrder hP).lieFiltrationReal x' q) :
    x = x' := by
  set L := P.lieFiltrationData hZ hU hOrder hP
  have : Smooth G.X.hom := P.isConnectedReductive.smooth
  have hT : IsSplitTorus P.S.toGrp := P.isMaximalSplitTorus.isSplitSubtorus.1
  -- the depth `q` as a non-negative real
  have hdepth : ∀ q : ℚ, 0 < q → ∃ t : NNReal, 0 < t ∧ (t : ℝ) = q := fun q hq =>
    ⟨Real.toNNReal q, Real.toNNReal_pos.2 (by exact_mod_cast hq),
      Real.coe_toNNReal _ (by exact_mod_cast hq.le)⟩
  have hL : ∀ (q : ℚ) (t : NNReal), 0 < q → (t : ℝ) = q →
      L.lieFiltration x t = L.lieFiltration x' t := by
    intro q t hq htq
    rw [← L.lieFiltrationReal_coe, ← L.lieFiltrationReal_coe, htq]
    exact h q hq
  apply eq_of_rootForm_vsub_eq_zero
  intro β
  obtain ⟨ν, -, hpos⟩ := RelativeRoot.exists_genericCocharacter_pairing_pos P.i hT
    (mem_relativeRoots.1 β.2).1
  obtain ⟨a, ha, hβa⟩ := P.apartment.exists_indivisiblePositiveRoot_eq_or_double
    hP.isAffineRootSystem_extendedAffineRoots hP.derivativeRoots_extendedAffineRoots ν
    ⟨β.2, hpos⟩
  have hblock : ∀ (q : ℚ) (t : NNReal), 0 < q → (t : ℝ) = q →
      L.rootBlockLie x ⟨a, ha.1.1⟩ t = L.rootBlockLie x' ⟨a, ha.1.1⟩ t :=
    fun q t hq htq => L.rootBlockLie_eq_of_lieFiltration_eq hP (hL q t hq htq) ha.1
  by_cases h2a : 2 • a ∈ relativeRoots P.i
  · have h2 : ∀ q : ℚ, 0 < q →
        P.filtration x (⟨2 • a, h2a⟩ : relativeRoots P.i).1 (q : ℝ) =
          P.filtration x' (⟨2 • a, h2a⟩ : relativeRoots P.i).1 (q : ℝ) := fun q hq => by
      obtain ⟨t, ht, htq⟩ := hdepth q hq
      have := filtration_double_eq_of_rootBlockLie_eq hZ hU hOrder hP ⟨a, ha.1.1⟩ h2a ht
        (hblock q t hq htq)
      rwa [htq] at this
    have h0 := rootForm_vsub_eq_zero_of_filtration_eq hP ⟨2 • a, h2a⟩ h2
    rw [rootForm_nsmul ha.1.1 2 h2a, LinearMap.smul_apply, smul_eq_mul] at h0
    rcases hβa with hβ | hβ
    · obtain rfl : β = ⟨a, ha.1.1⟩ := Subtype.ext hβ
      simpa using h0
    · obtain rfl : β = ⟨2 • a, h2a⟩ := Subtype.ext hβ
      rw [rootForm_nsmul ha.1.1 2 h2a, LinearMap.smul_apply, smul_eq_mul, h0]
  · have h1 : ∀ q : ℚ, 0 < q →
        P.filtration x (⟨a, ha.1.1⟩ : relativeRoots P.i).1 (q : ℝ) =
          P.filtration x' (⟨a, ha.1.1⟩ : relativeRoots P.i).1 (q : ℝ) := fun q hq => by
      obtain ⟨t, -, htq⟩ := hdepth q hq
      let α : relativeRoots P.i := ⟨a, ha.1.1⟩
      have h2α : 2 • α.1 ∉ relativeRoots P.i := h2a
      have hb : L.rootLie x α t = L.rootLie x' α t := by
        rw [← L.rootBlockLie_of_double_not_mem x α h2α t,
          ← L.rootBlockLie_of_double_not_mem x' α h2α t]
        exact hblock q t hq htq
      rw [← htq]
      exact filtration_eq_of_rootLie_eq_of_double_not_mem hZ hU hOrder hP α h2α hb
    rcases hβa with hβ | hβ
    · obtain rfl : β = ⟨a, ha.1.1⟩ := Subtype.ext hβ
      exact rootForm_vsub_eq_zero_of_filtration_eq hP _ h1
    · exact absurd (hβ ▸ β.2) h2a

end ParahoricBuildingData

end Langlands.Geometry.Building
