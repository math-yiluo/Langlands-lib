import Langlands.Geometry.Building.KPMoyPrasadRestrictionAssembly
import Langlands.Geometry.Building.KPMinimalCongruentLocalProperties
import Langlands.Geometry.Building.KPMoyPrasadUnramifiedCongruenceProof
import Langlands.Geometry.Building.MoyPrasadQuotientAssembly
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadAssemblyProof

/-! # The restriction assembly property of the unramified Moy–Prasad quotient -/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal BigOperators
open Langlands.GroupScheme Langlands.LocalGalois.Separable
open Langlands.BruhatTits.IntegralModels.TorusRootModelFamilyData

namespace Langlands.Geometry.Building

private def factorProduct {n : ℕ} {D : Fin n → Type u} [∀ i, Group (D i)]
    {Q : Type v} [CommGroup Q] (f : ∀ i, D i →* Q) : (∀ i, D i) →* Q where
  toFun p := ∏ i, f i (p i)
  map_one' := by simp
  map_mul' p q := by simp only [Pi.mul_apply, map_mul, Finset.prod_mul_distrib]

private theorem factorProduct_single {n : ℕ} {D : Fin n → Type u} [∀ i, Group (D i)]
    {Q : Type v} [CommGroup Q] (f : ∀ i, D i →* Q) (j : Fin n) (x : D j) :
    factorProduct f (Pi.mulSingle j x) = f j x := by
  change (∏ i, f i (Pi.mulSingle j x i)) = f j x
  rw [Finset.prod_eq_single j]
  · simp
  · intro i _ hne
    rw [Pi.mulSingle_eq_of_ne hne, map_one]
  · simp

private theorem finiteFactorExtension {Γ : Type u} [Group Γ] {A : Type v} [CommGroup A]
    {Jr Js : Subgroup Γ} (hcomm : ⁅Jr, Jr⁆ ≤ Js) {n : ℕ}
    (Dr Ds : Fin n → Subgroup Γ) (hDr : ∀ j, Dr j ≤ Jr)
    (hfactor : ∀ g : Jr, ∃ p : ∀ j, Dr j, (List.ofFn fun j => (p j : Γ)).prod = (g : Γ))
    (hdepth : ∀ p : ∀ j, Dr j,
      (List.ofFn fun j => (p j : Γ)).prod ∈ Js ↔ ∀ j, (p j : Γ) ∈ Ds j)
    (f : ∀ j, Dr j →* A) (hf : ∀ j, (Ds j).subgroupOf (Dr j) ≤ (f j).ker) :
    ∃! φ : Jr →* A, Js.subgroupOf Jr ≤ φ.ker ∧
      ∀ (j : Fin n) (z : Dr j), φ (Subgroup.inclusion (hDr j) z) = f j z := by
  let D := fun j => Subgroup.inclusion (hDr j)
  let N := Js.subgroupOf Jr
  let : N.Normal := subgroupOf_normal_of_commutator_le hcomm
  let Q := Jr ⧸ N
  let : CommGroup Q := quotientCommGroupOfCommutatorLE hcomm
  let q : Jr →* Q := QuotientGroup.mk' N
  let m := factorProduct (fun j => q.comp (D j))
  let a := factorProduct f
  have hm (p : ∀ j, Dr j) : m p = q ((List.ofFn fun j => D j (p j)).prod) := by
    change (∏ j, q (D j (p j))) = _
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
    rfl
  have hcoe (p : ∀ j, Dr j) :
      ((List.ofFn fun j => D j (p j)).prod : Γ) = (List.ofFn fun j => (p j : Γ)).prod := by
    change Jr.subtype (List.ofFn fun j => D j (p j)).prod = _
    rw [map_list_prod, List.map_ofFn]
    rfl
  have hsurj : Function.Surjective m := by
    intro y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk'_surjective N y
    obtain ⟨p, hp⟩ := hfactor g
    exact ⟨p, (hm p).trans (congrArg q (Subtype.ext ((hcoe p).trans hp)))⟩
  have hker : m.ker ≤ a.ker := by
    intro p hp
    have hq : q ((List.ofFn fun j => D j (p j)).prod) = 1 :=
      (hm p).symm.trans (MonoidHom.mem_ker.mp hp)
    have hJ : ((List.ofFn fun j => D j (p j)).prod : Γ) ∈ Js :=
      (QuotientGroup.eq_one_iff (N := N) _).mp hq
    have hd := (hdepth p).1 ((hcoe p) ▸ hJ)
    apply MonoidHom.mem_ker.mpr
    change (∏ j, f j (p j)) = 1
    exact Finset.prod_eq_one fun j _ => MonoidHom.mem_ker.mp (hf j (hd j))
  let e := QuotientGroup.quotientKerEquivOfSurjective m hsurj
  let lift : Q →* A := (QuotientGroup.lift m.ker a hker).comp e.symm.toMonoidHom
  have hlift (p : ∀ j, Dr j) : lift (m p) = a p := by
    have he : e (QuotientGroup.mk p) = m p := rfl
    rw [← he]
    exact (congrArg (QuotientGroup.lift m.ker a hker) (e.symm_apply_apply _)).trans
      (QuotientGroup.lift_mk m.ker hker p)
  let φ := lift.comp q
  have hrestr (j : Fin n) (z : Dr j) : φ (D j z) = f j z := by
    have he : m (Pi.mulSingle j z) = q (D j z) := factorProduct_single _ _ _
    exact (congrArg lift he.symm).trans
      ((hlift (Pi.mulSingle j z)).trans (factorProduct_single f j z))
  refine ⟨φ, ⟨?_, hrestr⟩, ?_⟩
  · intro g hg
    apply MonoidHom.mem_ker.mpr
    change lift (q g) = 1
    rw [show q g = 1 from (QuotientGroup.eq_one_iff (N := N) g).mpr hg, map_one]
  · intro ψ hψ
    ext g
    obtain ⟨p, hp⟩ := hfactor g
    have he : (List.ofFn fun j => D j (p j)).prod = g := Subtype.ext ((hcoe p).trans hp)
    rw [← he, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
    congr 1
    exact congrArg List.ofFn (funext fun j => (hψ.2 j _).trans (hrestr j _).symm)

section Unramified

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : MaximalUnramified.BuildingData F H) (hT : IsTorus B.centralizer.Z)
  (x : B.Apartment)

private theorem depthFactor_le (t : ℝ≥0) (j : Option B.IndivisibleRoot) :
    B.assemblyPieceGroup hT x t j ≤ B.minimalCongruentMoyPrasad hT x t := by
  cases j with
  | none => exact B.torusImageWith_le_moyPrasadWith _ x t
  | some a =>
      exact le_trans
        (le_iSup (fun b : relativeRoots B.i =>
          Subgroup.closure (B.apartment.filtrationBlock x (fun _ => (t : ℝ)) b)) a.1)
        le_sup_right

private def depthFactorHom {A : Type u} [CommGroup A] {r : ℝ≥0}
    (τ : (B.torusImageWith (B.minimalCongruentTorusFiltration hT) r) →* A)
    (ρ : ∀ a : B.IndivisibleRoot, B.rootBlockSubgroup x r a.1 →* A) :
    ∀ j, B.assemblyPieceGroup hT x r j →* A
  | none => τ
  | some a => ρ a

private theorem restrict_depthFactor {A : Type u} [CommGroup A] {r : ℝ≥0}
    (τ : (B.torusImageWith (B.minimalCongruentTorusFiltration hT) r) →* A)
    (ρ : ∀ a : B.IndivisibleRoot, B.rootBlockSubgroup x r a.1 →* A)
    (φ : B.minimalCongruentMoyPrasad hT x r →* A)
    (hτ : ∀ z : B.torusImageWith (B.minimalCongruentTorusFiltration hT) r,
      ∃ hz : (z : rationalPoints H) ∈ B.minimalCongruentMoyPrasad hT x r, φ ⟨z, hz⟩ = τ z)
    (hρ : ∀ (a : B.IndivisibleRoot) (z : B.rootBlockSubgroup x r a.1),
      ∃ hz : (z : rationalPoints H) ∈ B.minimalCongruentMoyPrasad hT x r, φ ⟨z, hz⟩ = ρ a z)
    (j : Option B.IndivisibleRoot) (z : B.assemblyPieceGroup hT x r j) :
    φ (Subgroup.inclusion (depthFactor_le B hT x r j) z) = depthFactorHom B hT x τ ρ j z := by
  cases j with
  | none =>
      obtain ⟨_, hz⟩ := hτ z
      exact hz
  | some a =>
      obtain ⟨_, hz⟩ := hρ a z
      exact hz

variable {B} {ν : cocharacterLattice B.S} {nneg npos : ℕ}
  {aneg : Fin nneg → relativeRoots B.i} {apos : Fin npos → relativeRoots B.i}
  (hneg : Set.range (fun j => (aneg j : characterLattice B.S)) =
    RelativeRoot.indivisiblePositiveRoots B.i (-ν))
  (hpos : Set.range (fun j => (apos j : characterLattice B.S)) =
    RelativeRoot.indivisiblePositiveRoots B.i ν)

private def orderedIndivisibleIndex :
    Fin (nneg + (npos + 1)) → Option B.IndivisibleRoot :=
  let neg (i : Fin nneg) : B.IndivisibleRoot :=
    ⟨aneg i, (show (aneg i : characterLattice B.S) ∈ RelativeRoot.indivisiblePositiveRoots B.i (-ν)
      from hneg ▸ Set.mem_range_self i).1⟩
  let pos (i : Fin npos) : B.IndivisibleRoot :=
    ⟨apos i, (show (apos i : characterLattice B.S) ∈ RelativeRoot.indivisiblePositiveRoots B.i ν
      from hpos ▸ Set.mem_range_self i).1⟩
  Fin.addCases (fun i => some (neg i)) (Fin.cases none (fun i => some (pos i)))

private theorem orderedIndivisibleIndex_surjective (hν : IsGenericCocharacter B.i ν) :
    Function.Surjective (orderedIndivisibleIndex hneg hpos) := by
  rintro (_ | a)
  · exact ⟨Fin.natAdd nneg 0, by
      simp only [orderedIndivisibleIndex, Fin.addCases_right, Fin.cases_zero]⟩
  · have hsign := hν a.1.1 a.1.2
    rcases lt_or_gt_of_ne hsign with hl | hg
    · have ha : a.1.1 ∈ RelativeRoot.indivisiblePositiveRoots B.i (-ν) :=
        ⟨a.2, by rw [map_neg]; exact neg_pos.mpr hl⟩
      obtain ⟨i, hi⟩ := hneg.symm ▸ ha
      refine ⟨Fin.castAdd (npos + 1) i, ?_⟩
      simp only [orderedIndivisibleIndex, Fin.addCases_left, Option.some.injEq]
      exact Subtype.ext (Subtype.ext hi)
    · have ha : a.1.1 ∈ RelativeRoot.indivisiblePositiveRoots B.i ν := ⟨a.2, hg⟩
      obtain ⟨i, hi⟩ := hpos.symm ▸ ha
      refine ⟨Fin.natAdd nneg i.succ, ?_⟩
      simp only [orderedIndivisibleIndex, Fin.addCases_right, Fin.cases_succ, Option.some.injEq]
      exact Subtype.ext (Subtype.ext hi)

private theorem coe_depthFactor (t : ℝ≥0) (j : Fin (nneg + (npos + 1))) :
    (B.assemblyPieceGroup hT x t (orderedIndivisibleIndex hneg hpos j) : Set (rationalPoints H)) =
      B.minimalCongruentFactorSet hT x t (orderedIntegralIndex (C := B) aneg apos j) := by
  rw [B.coe_assemblyPieceGroup]
  apply congrArg (B.minimalCongruentFactorSet hT x t)
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j
  · simp only [orderedIndivisibleIndex, orderedIntegralIndex, Fin.addCases_left, Option.map_some]
  · refine Fin.cases ?_ (fun k => ?_) i <;>
      simp only [orderedIndivisibleIndex, orderedIntegralIndex, Fin.addCases_right, Fin.cases_zero,
        Fin.cases_succ, Option.map_none, Option.map_some]

private theorem depthFactor_orderedFactors (r : ℝ≥0) (hr : 0 < r)
    (hν : IsGenericCocharacter B.i ν) (g : B.minimalCongruentMoyPrasad hT x r) :
    ∃ p : ∀ j, B.assemblyPieceGroup hT x r (orderedIndivisibleIndex hneg hpos j),
      (List.ofFn fun j => (p j : rationalPoints H)).prod = (g : rationalPoints H) := by
  obtain ⟨p, hp, he⟩ := B.minimalCongruentMoyPrasad_exists_orderedFactors hT x r hr ν hν
    aneg apos hneg hpos g.2
  refine ⟨fun j => ⟨p j, ?_⟩, he⟩
  change p j ∈ (B.assemblyPieceGroup hT x r (orderedIndivisibleIndex hneg hpos j) : Set (rationalPoints H))
  rw [coe_depthFactor hT x hneg hpos]
  exact hp j

private theorem depthFactor_orderedMembership
    (hOrdered : UnramifiedMoyPrasadOrderedFactorsStatement.{u})
    (r s : ℝ≥0) (hr : 0 < r) (hrs : r ≤ s) (hν : IsGenericCocharacter B.i ν)
    (hnegi : Function.Injective aneg) (hposi : Function.Injective apos)
    (p : ∀ j, B.assemblyPieceGroup hT x r (orderedIndivisibleIndex hneg hpos j)) :
    (List.ofFn fun j => (p j : rationalPoints H)).prod ∈ B.minimalCongruentMoyPrasad hT x s ↔
      ∀ j, (p j : rationalPoints H) ∈ B.assemblyPieceGroup hT x s (orderedIndivisibleIndex hneg hpos j) := by
  have hfactor := coe_depthFactor hT x hneg hpos
  have h := hOrdered F H B hT x r s hr hrs ν hν nneg npos aneg apos hnegi hneg hposi hpos
    (fun j => (p j : rationalPoints H)) (fun j => by
      rw [← hfactor]
      exact (p j).2)
  refine h.trans ⟨?_, ?_⟩
  · intro hd j
    change (p j : rationalPoints H) ∈
      (B.assemblyPieceGroup hT x s (orderedIndivisibleIndex hneg hpos j) : Set (rationalPoints H))
    rw [hfactor]
    exact hd j
  · intro hd j
    rw [← hfactor]
    exact hd j

end Unramified

set_option maxHeartbeats 400000 in
/-- The prescribed factor homomorphisms descend through the product onto the abelian
depth quotient, and ordered factorization gives uniqueness. -/
theorem unramifiedMoyPrasadRestrictionAssembly :
    UnramifiedMoyPrasadRestrictionAssemblyStatement.{u} := by
  intro hOrdered F _ _ _ _ H _ B hT x r s hr hrs hs A _ T U J τ ρ hτ hρ
  classical
  have : Smooth H.X.hom := B.isConnectedReductive.smooth
  obtain ⟨ν, hν⟩ := B.isMaximalSplitTorus.1.1.exists_genericCocharacter B.i
  obtain ⟨nneg, aneg, hnegi, hneg⟩ := B.exists_indivisiblePositiveRoots_injective_enumeration (-ν)
  obtain ⟨npos, apos, hposi, hpos⟩ := B.exists_indivisiblePositiveRoots_injective_enumeration ν
  let I := Fin (nneg + (npos + 1))
  let factor := B.assemblyPieceGroup hT x
  let idx : I → Option B.IndivisibleRoot := orderedIndivisibleIndex hneg hpos
  have hidx : Function.Surjective idx := orderedIndivisibleIndex_surjective hneg hpos hν
  have hsubset := depthFactor_le B hT x
  have hcomm : ⁅J r, J r⁆ ≤ J s :=
    (B.minimalCongruentMoyPrasad_commutator_le hT x r r).trans
      (B.moyPrasadWith_antitone (B.minimalCongruentTorusFiltration_antitone hT) x
        (by simpa only [two_mul] using hs))
  let f := depthFactorHom B hT x (r := r) τ ρ
  have hf : ∀ j, (factor s j).subgroupOf (factor r j) ≤ (f j).ker
    | none => hτ
    | some a => hρ a
  obtain ⟨φ, hφ, huniq⟩ := finiteFactorExtension hcomm
    (fun j => factor r (idx j)) (fun j => factor s (idx j)) (fun j => hsubset r (idx j))
    (depthFactor_orderedFactors hT x hneg hpos r hr hν)
    (depthFactor_orderedMembership hT x hneg hpos hOrdered r s hr hrs hν hnegi hposi)
    (fun j => f (idx j)) (fun j => hf (idx j))
  have hres (j : Option B.IndivisibleRoot) (z : factor r j) :
      φ (Subgroup.inclusion (hsubset r j) z) = f j z := by
    obtain ⟨i, rfl⟩ := hidx j
    exact hφ.2 i z
  refine ⟨φ, ⟨hφ.1, ?_, ?_⟩, ?_⟩
  · exact fun z => ⟨hsubset r none z.2, hres none z⟩
  · exact fun a z => ⟨hsubset r (some a) z.2, hres (some a) z⟩
  · intro ψ hψ
    exact huniq ψ ⟨hψ.1, fun i z => restrict_depthFactor B hT x (r := r) τ ρ ψ
      hψ.2.1 hψ.2.2 (idx i) z⟩

end Langlands.Geometry.Building
