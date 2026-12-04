import Langlands.Geometry.Building.KPMoyPrasadProductExistence
import Langlands.Geometry.Building.KPUnramifiedMoyPrasadAssemblyProof
import Langlands.Geometry.Building.KPLocalMoyPrasadIntersectionCell

/-! # The specified Moy–Prasad product comparison over the maximal unramified field -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal
open Langlands.GroupScheme Langlands.LocalGalois.Separable

namespace Langlands.Geometry.Building

open MaximalUnramified.BuildingData
open BruhatTits.IntegralModels (minimalCongruentFactorSet_subset)
open BruhatTits.IntegralModels.TorusRootModelFamilyData (orderedIntegralIndex)
open MoyPrasadPieceAssembly (exists_ofAdd_mk_eq exists_sum_of_mem_iSup mem_piece_of_sum_mem)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types true

section Pieces

variable {Γ M : Type*} [Group Γ] [AddCommGroup M]
  {Gr Gs : Subgroup Γ} {Ar As : AddSubgroup M} {n : ℕ}
  {Pr Ps : Fin n → Subgroup Γ} {Lr Ls W : Fin n → AddSubgroup M}

private theorem productHom_properties
    (hPr : ∀ j, Pr j ≤ Gr)
    (hfac : ∀ g ∈ Gr, ∃ p : Fin n → Γ, (∀ j, p j ∈ Pr j) ∧ (List.ofFn p).prod = g)
    (hdepth : ∀ p : Fin n → Γ, (∀ j, p j ∈ Pr j) →
      ((List.ofFn p).prod ∈ Gs ↔ ∀ j, p j ∈ Ps j))
    (hLr : ∀ j, Lr j ≤ Ar)
    (hAr : ∀ X ∈ Ar, ∃ w : Fin n → M, (∀ j, w j ∈ Lr j) ∧ ∑ j, w j = X)
    (hAs : ∀ X ∈ As, ∃ w : Fin n → M, (∀ j, w j ∈ Ls j) ∧ ∑ j, w j = X)
    (hLrW : ∀ j, Lr j ≤ W j) (hLsW : ∀ j, Ls j ≤ W j)
    (hW : ∀ w : Fin n → M, (∀ j, w j ∈ W j) → ∑ j, w j = 0 → ∀ j, w j = 0)
    (φ : MoyPrasadHom Gr Ar As) (hφ : Gs.subgroupOf Gr ≤ φ.ker)
    (pieceHom : ∀ j, MoyPrasadHom (Pr j) (Lr j) (Ls j))
    (hPieceSurj : ∀ j, Function.Surjective (pieceHom j))
    (hPieceKer : ∀ j, (pieceHom j).ker = (Ps j).subgroupOf (Pr j))
    (hPieceHom : ∀ j, MoyPrasadHom.Commutes (MonoidHom.id Γ) (AddMonoidHom.id M) (pieceHom j) φ) :
    Function.Surjective φ ∧ φ.ker = Gs.subgroupOf Gr := by
  classical
  let inc (j : Fin n) : Pr j →* Gr := Subgroup.inclusion (hPr j)
  have hprod (g : Gr) (p : ∀ j, Pr j) (hp : (List.ofFn fun j => (p j : Γ)).prod = g) :
      g = (List.ofFn fun j => inc j (p j)).prod := by
    apply Subtype.ext
    rw [SubmonoidClass.coe_list_prod, List.map_ofFn]
    exact hp.symm
  have hvalue (p : ∀ j, Pr j) (X : ∀ j, Lr j)
      (hX : ∀ j, pieceHom j (p j) = Multiplicative.ofAdd (QuotientAddGroup.mk (X j))) :
      φ ((List.ofFn fun j => inc j (p j)).prod) = Multiplicative.ofAdd
        (QuotientAddGroup.mk (⟨∑ j, (X j : M), Ar.sum_mem fun j _ => hLr j (X j).2⟩ : Ar)) := by
    have hrep (j : Fin n) := hPieceHom j (p j) (inc j (p j)) rfl (X j)
      ⟨X j, hLr j (X j).2⟩ rfl (hX j)
    rw [map_list_prod, List.map_ofFn, List.prod_ofFn]
    simp only [Function.comp_apply, hrep, ← ofAdd_sum, ← QuotientAddGroup.mk_sum]
    congr 2
    exact Subtype.ext (by simp only [AddSubmonoidClass.coe_finsetSum])
  constructor
  · intro y
    obtain ⟨⟨X, hX⟩, rfl⟩ := exists_ofAdd_mk_eq _ y
    obtain ⟨w, hw, rfl⟩ := hAr X hX
    choose p hp using fun j => hPieceSurj j (Multiplicative.ofAdd (QuotientAddGroup.mk (⟨w j, hw j⟩ : Lr j)))
    exact ⟨_, hvalue p (fun j => ⟨w j, hw j⟩) hp⟩
  · refine le_antisymm (fun g hg => ?_) hφ
    obtain ⟨p, hp, hpg⟩ := hfac g g.2
    choose X hX using fun j => exists_ofAdd_mk_eq _ (pieceHom j ⟨p j, hp j⟩)
    change φ g = 1 at hg
    rw [hprod g (fun j => ⟨p j, hp j⟩) hpg, hvalue _ X hX, ofAdd_eq_one,
      QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf] at hg
    have hmem : (List.ofFn p).prod ∈ Gs := (hdepth p hp).2 (by
      intro j
      have hj := mem_piece_of_sum_mem hAs hLsW hW (fun j => (X j : M))
        (fun j => hLrW j (X j).2) hg j
      have hker : (⟨p j, hp j⟩ : Pr j) ∈ (pieceHom j).ker := by
        rw [MonoidHom.mem_ker, hX j, ofAdd_eq_one, QuotientAddGroup.eq_zero_iff,
          AddSubgroup.mem_addSubgroupOf]
        exact hj
      rwa [hPieceKer j, Subgroup.mem_subgroupOf] at hker)
    change (g : Γ) ∈ Gs
    rwa [hpg] at hmem

private theorem quotientMap_bijective_of_injective {N : Type*} [AddCommGroup N]
    (f : M →+ N) (hf : Function.Injective f) (A B : AddSubgroup M) :
    Function.Bijective (addSubgroupQuotientMap f
      (B₁ := A.map f) (B₂ := B.map f) (fun X hX => ⟨X, hX, rfl⟩)
      (fun X hX => ⟨X, hX, rfl⟩)) := by
  constructor
  · apply (injective_iff_map_eq_zero _).2
    intro q hq
    obtain ⟨X, rfl⟩ := QuotientAddGroup.mk_surjective q
    rw [addSubgroupQuotientMap_mk, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_addSubgroupOf] at hq
    obtain ⟨Y, hY, heq⟩ := hq
    rw [QuotientAddGroup.eq_zero_iff, AddSubgroup.mem_addSubgroupOf]
    exact hf heq ▸ hY
  · intro q
    obtain ⟨⟨X, Y, hY, rfl⟩, rfl⟩ := QuotientAddGroup.mk_surjective q
    exact ⟨QuotientAddGroup.mk ⟨Y, hY⟩, rfl⟩

end Pieces

namespace MaximalUnramified.BuildingData

set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 150000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {H : GroupScheme (Spec (CommRingCat.of (inertiaFixedField F)))} [IsAffineHom H.X.hom]
  (B : BuildingData F H) (hT : IsTorus B.centralizer.Z)

local notation "O" => fixedFieldIntegers F
local notation "T" => B.centralizerTorus hT
local notation "tLie" => (fun v => Submodule.toAddSubgroup (minimalCongruentLie F T hT v))
local notation "tPts" => B.minimalCongruentTorusFiltration hT
local notation "iPts" => rationalPoints.map B.centralizer.j
local notation "iLie" => LinearMap.toAddMonoidHom (GenericLie.map O B.centralizer.j)
local notation "tImg" => B.torusImageWith tPts
local notation "tImgLie" => (fun v => Submodule.toAddSubgroup (B.minimalCongruentTorusLie hT v))

private theorem centralizerLie_injective : Function.Injective iLie := by
  have : Mono B.centralizer.j.hom.hom := B.centralizer.isRepresentedBy.1
  intro Y Y' e
  change GenericLie.map O B.centralizer.j Y = GenericLie.map O B.centralizer.j Y' at e
  rw [GenericLie.map_apply, GenericLie.map_apply] at e
  exact (GenericLie.equiv O _).injective
    (Lie.targetMapLinear_injective B.centralizer.j (inertiaFixedField F)
      ((GenericLie.equiv O H).symm.injective e))

private def centralizerPointEquiv (v : ℝ≥0) : tPts v ≃* tImg v :=
  (tPts v).equivMapOfInjective iPts B.centralizer_map_injective

private def centralizerQuotientMap (r s : ℝ≥0) :
    (tLie r ⧸ (tLie s).addSubgroupOf (tLie r)) →+
      (tImgLie r ⧸ (tImgLie s).addSubgroupOf (tImgLie r)) :=
  addSubgroupQuotientMap iLie (fun X hX => ⟨X, hX, rfl⟩) (fun X hX => ⟨X, hX, rfl⟩)

private theorem centralizerQuotientMap_bijective (r s : ℝ≥0) :
    Function.Bijective (B.centralizerQuotientMap hT r s) :=
  quotientMap_bijective_of_injective iLie (centralizerLie_injective B) (tLie r) (tLie s)

private def torusImageHom {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak : IsWeaklyInducedTorus F T) : MoyPrasadHom (tImg r) (tImgLie r) (tImgLie s) :=
  (B.centralizerQuotientMap hT r s).toMultiplicative.comp
    ((moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak).comp
      (B.centralizerPointEquiv hT r).symm.toMonoidHom)

private theorem torusImageHom_properties {r s : ℝ≥0} (hr : 0 < r) (hrs : r ≤ s) (hs : s ≤ 2 * r)
    (hWeak : IsWeaklyInducedTorus F T) :
    Function.Surjective (B.torusImageHom hT hr hrs hs hWeak) ∧
      (B.torusImageHom hT hr hrs hs hWeak).ker = (tImg s).subgroupOf (tImg r) := by
  let e := minimalCongruentMoyPrasadOfWeaklyInduced F T hT r s hr hrs hs hWeak
  have hsurj : Function.Surjective (moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak) := by
    intro y
    obtain ⟨q, rfl⟩ := e.surjective y
    obtain ⟨z, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨z, rfl⟩
  refine ⟨(B.centralizerQuotientMap_bijective hT r s).2.comp
    (hsurj.comp (B.centralizerPointEquiv hT r).symm.surjective), ?_⟩
  ext z
  obtain ⟨z, rfl⟩ := (B.centralizerPointEquiv hT r).surjective z
  rw [MonoidHom.mem_ker]
  change (B.centralizerQuotientMap hT r s).toMultiplicative
    (moyPrasadWeaklyInducedTorusHom F T hT hr hrs hs hWeak
      ((B.centralizerPointEquiv hT r).symm ((B.centralizerPointEquiv hT r) z))) = 1 ↔ _
  rw [MulEquiv.symm_apply_apply]
  change Multiplicative.ofAdd ((B.centralizerQuotientMap hT r s)
    (Multiplicative.toAdd (e (QuotientGroup.mk z)))) = 1 ↔ _
  rw [ofAdd_eq_one, ← (B.centralizerQuotientMap hT r s).map_zero,
    (B.centralizerQuotientMap_bijective hT r s).1.eq_iff]
  change e (QuotientGroup.mk z) = 1 ↔ _
  rw [MulEquiv.map_eq_one_iff, QuotientGroup.eq_one_iff, Subgroup.mem_subgroupOf,
    Subgroup.mem_subgroupOf]
  constructor
  · intro hz
    exact ⟨z, hz, rfl⟩
  · rintro ⟨z', hz', heq⟩
    exact B.centralizer_map_injective heq ▸ hz'

end MaximalUnramified.BuildingData

set_option maxHeartbeats 4600000 in
/-- The factor homomorphisms, with their prescribed restrictions, determine the comparison
onto the quotient of the unramified Lie lattices. -/
theorem unramifiedMoyPrasadProductExistence_of
    (hordered : UnramifiedMoyPrasadOrderedFactorsStatement.{u})
    (hassembly : UnramifiedMoyPrasadRestrictionAssemblyStatement.{u})
    (hgrading : UnramifiedMoyPrasadLieGradingStatement.{u})
    (hroot : UnramifiedMoyPrasadRootComparisonStatement.{u}) :
    UnramifiedMoyPrasadProductExistenceStatement.{u} := by
  intro F _ _ _ _ H _ B hT x r s hr hrs hs hWeak
  classical
  let Mr := B.moyPrasadDepthModel hT x r
  let Ms := B.moyPrasadDepthModel hT x s
  let Ar := Mr.model.lieLattice.toAddSubgroup
  let As := Ms.model.lieLattice.toAddSubgroup
  let Gr := B.minimalCongruentMoyPrasad hT x r
  let Gs := B.minimalCongruentMoyPrasad hT x s
  let P (v : ℝ≥0) := B.assemblyPieceGroup hT x v
  let R := B.assemblyPieceLie hT Mr.model r
  let S := B.assemblyPieceLie hT Ms.model s
  let W := B.assemblyPieceWeight
  have hGradingR := hgrading F H B hT x r Mr.model Mr.smooth Mr.points_eq
  have hGradingS := hgrading F H B hT x s Ms.model Ms.smooth Ms.points_eq
  have hR (o) : (R o).toAddSubgroup ≤ Ar := assemblyPieceLie_le hGradingR.2 o
  have hS (o) : (S o).toAddSubgroup ≤ As := assemblyPieceLie_le hGradingS.2 o
  choose ρ hρ using hroot F H B hT x r s hr hrs hs
  let τ := B.torusImageHom hT hr hrs hs hWeak
  let pieceHom := B.assemblyPieceHom hT x r s Mr.model Ms.model τ ρ
  let includePiece (o : Option B.IndivisibleRoot) := addSubgroupQuotientMap
    (AddMonoidHom.id (GenericLie (fixedFieldIntegers F) H))
      (fun _ hX => hR o hX) (fun _ hX => hS o hX)
  let α (o : Option B.IndivisibleRoot) : P r o →* Multiplicative (Ar ⧸ As.addSubgroupOf Ar) :=
    (includePiece o).toMultiplicative.comp (pieceHom o)
  have hPieceHom (o : Option B.IndivisibleRoot) :
      Function.Surjective (pieceHom o) ∧ (pieceHom o).ker = (P s o).subgroupOf (P r o) := by
    cases o with
    | none => exact B.torusImageHom_properties hT hr hrs hs hWeak
    | some a => exact ⟨(hρ a).2.1, (hρ a).2.2.1⟩
  have hα (o : Option B.IndivisibleRoot) : (P s o).subgroupOf (P r o) ≤ (α o).ker := by
    intro p hp
    have hm : p ∈ (pieceHom o).ker := (hPieceHom o).2.symm ▸ hp
    have he : pieceHom o p = 1 := hm
    change (includePiece o).toMultiplicative (pieceHom o p) = 1
    rw [he, map_one]
  obtain ⟨φ, ⟨hφ, hφT, hφR⟩, -⟩ := hassembly hordered F H B hT x r s hr hrs hs
    (Multiplicative (Ar ⧸ As.addSubgroupOf Ar)) (α none) (fun a => α (some a)) (hα none)
    (fun a => hα (some a))
  have hrestriction (o : Option B.IndivisibleRoot) (g : P r o) :
      ∃ hg : (g : rationalPoints H) ∈ Gr, φ ⟨g, hg⟩ = α o g := by
    cases o with
    | none => exact hφT g
    | some a => exact hφR a g
  have hcommutes (o : Option B.IndivisibleRoot) :
      MoyPrasadHom.Commutes (MonoidHom.id (rationalPoints H))
        (AddMonoidHom.id (GenericLie (fixedFieldIntegers F) H)) (pieceHom o) φ := by
    intro g g' hg X Y hY hX
    obtain ⟨hg', he⟩ := hrestriction o g
    obtain rfl : g' = (⟨g, hg'⟩ : Gr) := Subtype.ext hg
    rw [he]
    change (includePiece o).toMultiplicative (pieceHom o g) = _
    rw [hX]
    change (Y : GenericLie (fixedFieldIntegers F) H) = X at hY
    have hXY : (⟨(X : GenericLie (fixedFieldIntegers F) H), hR o X.2⟩ : Ar) = Y :=
      Subtype.ext hY.symm
    exact congrArg (fun Z : Ar => Multiplicative.ofAdd (QuotientAddGroup.mk Z)) hXY
  have hspecified : B.IsMoyPrasadProductHom hT x hr hrs hs hWeak φ := by
    refine ⟨?_, fun a => ⟨ρ a, (hρ a).1, hcommutes (some a)⟩⟩
    intro z g hg X Y hY hX
    let z' := B.centralizerPointEquiv hT r z
    have hτ : pieceHom none z' = Multiplicative.ofAdd (QuotientAddGroup.mk
        (⟨GenericLie.map (fixedFieldIntegers F) B.centralizer.j X, ⟨X, X.2, rfl⟩⟩ :
          (R none).toAddSubgroup)) := by
      change (B.centralizerQuotientMap hT r s).toMultiplicative
        (moyPrasadWeaklyInducedTorusHom F (B.centralizerTorus hT) hT hr hrs hs hWeak
          ((B.centralizerPointEquiv hT r).symm z')) = _
      rw [show (B.centralizerPointEquiv hT r).symm z' = z from MulEquiv.symm_apply_apply _ _]
      exact (congrArg (B.centralizerQuotientMap hT r s).toMultiplicative hX).trans rfl
    exact hcommutes none z' g hg _ Y hY hτ
  obtain ⟨ν, hν⟩ := B.exists_genericCocharacter
  obtain ⟨nneg, npos, neg, pos, hnegi, hneg, hposi, hpos, hidxi, hidxs⟩ := B.exists_assemblyIndex hν
  let idx := assemblyIndex neg pos
  let aneg (j : Fin nneg) := (neg j).1
  let apos (j : Fin npos) := (pos j).1
  have hpiece v j (p : rationalPoints H) : p ∈ P v (idx j) ↔ p ∈
      B.minimalCongruentFactorSet hT x v (orderedIntegralIndex (C := B) aneg apos j) := by
    change p ∈ (B.assemblyPieceGroup hT x v (idx j) : Set (rationalPoints H)) ↔ _
    rw [B.coe_assemblyPieceGroup, orderedIntegralIndex_eq_map_assemblyIndex neg pos j]
  have hPr j : P r (idx j) ≤ Gr := fun p hp => minimalCongruentFactorSet_subset B hT x r _
    ((hpiece r j p).1 hp)
  have hfac (g : rationalPoints H) (hg : g ∈ Gr) :
      ∃ p : Fin (nneg + (npos + 1)) → rationalPoints H,
        (∀ j, p j ∈ P r (idx j)) ∧ (List.ofFn p).prod = g := by
    obtain ⟨p, hp, hprod⟩ := B.minimalCongruentMoyPrasad_exists_orderedFactors hT x r hr ν hν
      aneg apos hneg hpos hg
    exact ⟨p, fun j => (hpiece r j (p j)).2 (hp j), hprod⟩
  have hdepth p (hp : ∀ j, p j ∈ P r (idx j)) : (List.ofFn p).prod ∈ Gs ↔
      ∀ j, p j ∈ P s (idx j) :=
    (hordered F H B hT x r s hr hrs ν hν nneg npos aneg apos hnegi hneg hposi hpos p
      (fun j => (hpiece r j (p j)).1 (hp j))).trans
        (forall_congr' fun j => (hpiece s j (p j)).symm)
  have hAr (X : GenericLie (fixedFieldIntegers F) H) (hX : X ∈ Ar) :
      ∃ w : Fin (nneg + (npos + 1)) → GenericLie (fixedFieldIntegers F) H,
        (∀ j, w j ∈ R (idx j)) ∧ ∑ j, w j = X := by
    change X ∈ Mr.model.lieLattice at hX
    rw [eq_iSup_assemblyPieceLie hGradingR.2] at hX
    exact exists_sum_of_mem_iSup R idx hidxs hX
  have hAs (X : GenericLie (fixedFieldIntegers F) H) (hX : X ∈ As) :
      ∃ w : Fin (nneg + (npos + 1)) → GenericLie (fixedFieldIntegers F) H,
        (∀ j, w j ∈ S (idx j)) ∧ ∑ j, w j = X := by
    change X ∈ Ms.model.lieLattice at hX
    rw [eq_iSup_assemblyPieceLie hGradingS.2] at hX
    exact exists_sum_of_mem_iSup S idx hidxs hX
  obtain ⟨hsurj, hker⟩ := productHom_properties
    (W := fun j => (W (idx j)).toAddSubgroup) hPr hfac hdepth (fun j => hR (idx j)) hAr hAs
    (fun j => assemblyPieceLie_le_weight hGradingR.1 (idx j))
    (fun j => assemblyPieceLie_le_weight hGradingS.1 (idx j))
    (B.eq_zero_of_sum_mem_assemblyPieceWeight hν hidxi) φ hφ (fun j => pieceHom (idx j))
    (fun j => (hPieceHom _).1) (fun j => (hPieceHom _).2) (fun j => hcommutes _)
  refine ⟨φ, hspecified, hsurj, hker, ?_⟩
  intro ψ hψ
  have hagree (o : Option B.IndivisibleRoot) (g : P r o) (hg : (g : rationalPoints H) ∈ Gr) :
      ψ ⟨g, hg⟩ = φ ⟨g, hg⟩ := by
    cases o with
    | none =>
      obtain ⟨z, rfl⟩ := (B.centralizerPointEquiv hT r).surjective g
      obtain ⟨X, hX⟩ := exists_ofAdd_mk_eq _
        (moyPrasadWeaklyInducedTorusHom F (B.centralizerTorus hT) hT hr hrs hs hWeak z)
      let Y : Ar := ⟨GenericLie.map (fixedFieldIntegers F) B.centralizer.j X.1,
        hR none ⟨X.1, X.2, rfl⟩⟩
      exact (hψ.1 z _ rfl X Y rfl hX).trans (hspecified.1 z _ rfl X Y rfl hX).symm
    | some a =>
      obtain ⟨ρ', hρ', hψ'⟩ := hψ.2 a
      have he := (hρ a).2.2.2 _ hρ'
      subst ρ'
      obtain ⟨X, hX⟩ := exists_ofAdd_mk_eq _ (ρ a g)
      let Y : Ar := ⟨X, hR (some a) X.2⟩
      exact (hψ' g _ rfl X Y rfl hX).trans (hcommutes (some a) g _ rfl X Y rfl hX).symm
  refine MonoidHom.ext fun g => ?_
  obtain ⟨p, hp, hpg⟩ := hfac g g.2
  let q (j : Fin (nneg + (npos + 1))) : Gr := ⟨p j, hPr j (hp j)⟩
  have he : g = (List.ofFn q).prod := Subtype.ext (by
    rw [SubmonoidClass.coe_list_prod, List.map_ofFn]
    exact hpg.symm)
  rw [he, map_list_prod, map_list_prod, List.map_ofFn, List.map_ofFn]
  exact congrArg (fun f => (List.ofFn f).prod)
    (funext fun j => hagree (idx j) ⟨p j, hp j⟩ (hPr j (hp j)))

end Langlands.Geometry.Building
