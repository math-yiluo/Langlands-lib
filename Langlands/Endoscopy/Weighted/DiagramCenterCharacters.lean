import Langlands.Endoscopy.Weighted.DiagramCentralProjection
import Langlands.Endoscopy.Weighted.DiagramPinnedOrigin
import Langlands.GroupScheme.Reductive.SplitRootKernelCenterProof
import Langlands.GroupScheme.CentralIsogeny.RootDatumHomConstruction

/-! # The full center under the endoscopic torus quotient -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted.DiagramReference

open GroupScheme GaloisPointComparison

set_option maxHeartbeats 800000

section Split

variable {k : Type u} [Field k] [IsAlgClosed k]
  {G H : GroupScheme (Spec (CommRingCat.of k))}
  {T U : CommGroupScheme (Spec (CommRingCat.of k))}

/-- Commutation with all geometric points gives centrality on all test
schemes by applying density to the inner automorphism. -/
private theorem central (hG : IsConnectedReductive G) (x : rationalPoints G)
    (hx : x ∈ Subgroup.center (rationalPoints G)) :
    x ∈ (center G).carrier (Over.mk (𝟙 _)) := by
  let := hG.isAffineHom
  let := hG.smooth
  let : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ G.X.hom
  have he : (G.innerIso x).hom.hom.hom = 𝟙 G.X := by
    apply hom_ext_rationalPoints
    intro z
    rw [Category.comp_id]
    exact (rationalPoints_map_innerIso_hom G x z).trans (by
      rw [← Subgroup.mem_center_iff.mp hx z, mul_inv_cancel_right])
  intro W t y
  have h := comp_innerIso_hom G x W y
  rw [he, Category.comp_id] at h
  rw [PinnedAutomorphismGroup.comp_eq_constantPoint t x]
  exact (mul_inv_eq_iff_eq_mul.mp h.symm)

/-- A map between split maximal tori whose pullback preserves the integral
root lattices takes central torus points to central points, including the
finite components of the center. -/
theorem central_of_root_lattice [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    (hG : IsConnectedReductive G) (hH : IsConnectedReductive H)
    (t : T.toGrp ⟶ G) (j : U.toGrp ⟶ H) (ht : IsMaximalTorus t) (hj : IsMaximalTorus j)
    (f : T.toGrp ⟶ U.toGrp)
    (hf : ∀ χ ∈ roots j, characterLattice.comapHom f χ ∈ AddSubgroup.closure (roots t))
    (z : rationalPoints T.toGrp) (hz : rationalPoints.map t z ∈ Subgroup.center (rationalPoints G)) :
    rationalPoints.map j (rationalPoints.map f z) ∈ Subgroup.center (rationalPoints H) := by
  let := ht.2.1.mono_overHom
  have hT := toriAreSplit_of_isSepClosed k _ ht.1
  have hU := toriAreSplit_of_isSepClosed k _ hj.1
  obtain ⟨x, hx, hχ⟩ := (splitRootKernelCenter k G T t hG hT ht _ _).mp (central hG _ hz)
  have he : x = z := (cancel_mono t.hom.hom).mp hx
  subst x
  apply center_carrier_le_center
  apply (splitRootKernelCenter k H U j hH hU hj _ _).mpr
  refine ⟨z ≫ f.hom.hom, rfl, ?_⟩
  intro χ hχ'
  rw [characterLattice.pointCharacters_comp_hom]
  generalize h : characterLattice.comapHom f χ = ψ
  have hψ := h ▸ hf χ hχ'
  clear h
  induction hψ using AddSubgroup.closure_induction with
  | mem x hx => exact hχ x hx
  | zero => exact map_one _
  | add x y _ _ hx hy => rw [ofAdd_add, map_mul, hx, hy, one_mul]
  | neg x _ hx => rw [ofAdd_neg, map_inv, hx, inv_one]

end Split

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (D : DiagramReference F)

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (baseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (baseMap F (SeparableClosure F))
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

/-- Each endoscopic root pulls back to an integral combination of roots
in the original Levi. -/
def PreservesRootLattice : Prop :=
  letI : IsAffineHom ((𝔹).obj D.G).X.hom :=
    (D.redG.baseChange_of_algebraicExtension (K := Ω)).isAffineHom
  letI : IsAffineHom ((𝔹).obj D.H).X.hom :=
    (D.redH.baseChange_of_algebraicExtension (K := Ω)).isAffineHom
  ∀ χ ∈ roots (T := (𝕋).obj D.U) ((𝔹).map D.u),
    characterLattice.comapHom (T := (𝕋).obj D.T) (Q := (𝕋).obj D.U) D.ξ χ ∈
      AddSubgroup.closure (roots (T := (𝕋).obj D.T) ((𝔹).map D.t))

/-- The twist acts on the geometric characters by pullback. -/
def pullTwist : characterLattice ((𝕋).obj D.T) →+ characterLattice ((𝕋).obj D.T) :=
  characterLattice.comapHom ((𝔹).map D.α.asIso.hom)

/-- Sum a character once around its twist orbit. -/
def orbitNorm (α : characterLattice ((𝕋).obj D.T)) : characterLattice ((𝕋).obj D.T) :=
  ∑ i ∈ Finset.range (Function.minimalPeriod D.pullTwist α), (D.pullTwist^[i]) α

/-- The part of the endoscopic root table needed for centrality. Each
endoscopic root pulls back to a root norm or twice a root norm. -/
def HasRootNorms : Prop :=
  letI : IsAffineHom ((𝔹).obj D.G).X.hom :=
    (D.redG.baseChange_of_algebraicExtension (K := Ω)).isAffineHom
  letI : IsAffineHom ((𝔹).obj D.H).X.hom :=
    (D.redH.baseChange_of_algebraicExtension (K := Ω)).isAffineHom
  ∀ χ ∈ roots (T := (𝕋).obj D.U) ((𝔹).map D.u),
    ∃ α ∈ roots (T := (𝕋).obj D.T) ((𝔹).map D.t),
      let x := characterLattice.comapHom (T := (𝕋).obj D.T) (Q := (𝕋).obj D.U) D.ξ χ
      x = D.orbitNorm α ∨ x = 2 • D.orbitNorm α

theorem preservesRootLattice_of_norms (hn : D.HasRootNorms) : D.PreservesRootLattice := by
  have hG : IsConnectedReductive ((𝔹).obj D.G) :=
    D.redG.baseChange_of_algebraicExtension (K := Ω)
  let := hG.smooth
  let := hG.isAffineHom
  let := D.redG.isAffineHom
  let := D.redG.smooth
  let t : ((𝕋).obj D.T).toGrp ⟶ (𝔹).obj D.G := (𝔹).map D.t
  have ht : IsMaximalTorus t := (maximalTorusBaseChange F Ω _ _ D.t
    D.maxT.1 D.maxT.2.1).mp D.maxT
  have hs := toriAreSplit_of_isSepClosed Ω _ ht.1
  have hsq : t ≫ (𝔹).map D.θ.asIso.hom = (𝔹).map D.α.asIso.hom ≫ t := by
    have e := congrArg (𝔹).map D.restrict
    rw [Functor.map_comp, Functor.map_comp] at e
    exact e
  have hm : Set.MapsTo D.pullTwist (roots t) (roots t) :=
    ((isCentralIsogeny_of_isIso ((𝔹).map D.θ.asIso.hom)).roots_bijOn_of_torusRestriction
      hs hs (Additive.ofMul ((𝔹).map D.α.asIso.hom)) hsq
      (isCentralIsogeny_of_isIso ((𝔹).map D.α.asIso.hom)).isIsogeny).mapsTo
  intro χ hχ
  obtain ⟨α, hα, he⟩ := hn χ hχ
  have hmem : D.orbitNorm α ∈ AddSubgroup.closure (roots t) := by
    apply AddSubgroup.sum_mem
    intro i _
    exact AddSubgroup.subset_closure (hm.iterate i hα)
  rcases he with he | he
  · rw [he]
    exact hmem
  · rw [he, two_smul]
    exact AddSubgroup.add_mem _ hmem hmem

/-- The center condition of the pinning correction follows from the
integral root condition on the quotient. -/
theorem mapsCenter_of_root_lattice (hD : D.PreservesRootLattice)
    {G : GroupScheme (Spec (CommRingCat.of F))} (m : D.G ⟶ G) [Mono m.hom.hom] :
    D.MapsCenter m := by
  let := D.redG.isAffineHom
  let := D.redH.isAffineHom
  let := D.redG.smooth
  let := D.redH.smooth
  let := (D.redG.baseChange_of_algebraicExtension (K := Ω)).isAffineHom
  let := (D.redH.baseChange_of_algebraicExtension (K := Ω)).isAffineHom
  have ht := (maximalTorusBaseChange F Ω _ _ D.t D.maxT.1 D.maxT.2.1).mp D.maxT
  have hu := (maximalTorusBaseChange F Ω _ _ D.u D.maxU.1 D.maxU.2.1).mp D.maxU
  intro z hz
  have hz' : affinePointsTarget D.T.toGrp D.t 𝔸 z ∈ Subgroup.center (D.G.affinePoints 𝔸) := by
    apply Subgroup.mem_center_iff.mpr
    intro x
    apply (cancel_mono m.hom.hom).mp
    rw [MonObj.mul_comp, MonObj.mul_comp, affinePointsTarget_apply, Category.assoc]
    exact Subgroup.mem_center_iff.mp hz (D.G.affinePointsTarget m 𝔸 x)
  obtain ⟨x, rfl⟩ := (baseChangeCoeffEquiv F Ω D.T.toGrp).surjective z
  rw [← baseChangeCoeffEquiv_map] at hz'
  have hx : rationalPoints.map ((𝔹).map D.t) x ∈
      Subgroup.center (rationalPoints (baseChanged F Ω D.G)) := by
    apply Subgroup.mem_center_iff.mpr
    intro a
    apply (baseChangeCoeffEquiv F Ω D.G).injective
    rw [map_mul, map_mul]
    exact Subgroup.mem_center_iff.mp hz' _
  have hy := central_of_root_lattice (T := (𝕋).obj D.T) (U := (𝕋).obj D.U)
    (D.redG.baseChange_of_algebraicExtension (K := Ω))
    (D.redH.baseChange_of_algebraicExtension (K := Ω)) _ _ ht hu D.ξ hD x hx
  have hz'' : diagramExtensionPoints D.ξ (baseChangeCoeffEquiv F Ω D.T.toGrp x) =
      baseChangeCoeffEquiv F Ω D.U.toGrp (rationalPoints.map D.ξ x) := by
    simp only [diagramExtensionPoints, MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom,
      MulEquiv.symm_apply_apply]
  rw [hz'', ← baseChangeCoeffEquiv_map]
  apply Subgroup.mem_center_iff.mpr
  intro a
  obtain ⟨a, rfl⟩ := (baseChangeCoeffEquiv F Ω D.H).surjective a
  rw [← map_mul, ← map_mul]
  exact congrArg (baseChangeCoeffEquiv F Ω D.H) (Subgroup.mem_center_iff.mp hy a)

theorem mapsCenter_of_norms (hn : D.HasRootNorms)
    {G : GroupScheme (Spec (CommRingCat.of F))} (m : D.G ⟶ G) [Mono m.hom.hom] :
    D.MapsCenter m :=
  D.mapsCenter_of_root_lattice (D.preservesRootLattice_of_norms hn) m

end Langlands.Endoscopy.Weighted.DiagramReference
