import Langlands.Endoscopy.Weighted.DiagramMatchingTransportCore
import Langlands.Endoscopy.Weighted.DiagramMatchingTransport
import Langlands.Endoscopy.Weighted.DiagramRegularWeyl
import Langlands.Endoscopy.Weighted.DiagramWeylRealization
import Langlands.Endoscopy.Weighted.DiagramGeometricClassProof
import Langlands.Ngo.Counting.TorusComparisonProof
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction
import Langlands.GroupScheme.RelativeLevi.BorelTransport
import Langlands.GroupScheme.RelativeLevi.HenselianQuasiSplitProof
import Langlands.GroupScheme.Reductive.BaseChange
import Mathlib.FieldTheory.Galois.Profinite

/-! # Compatible Galois transport from regular Weyl transport and realization -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Topology

namespace Langlands.Endoscopy.Weighted

open GroupScheme LocalGalois.Separable

universe v

section Field

variable {F : Type} [Field F]

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

/-- Homomorphisms of group schemes over `F` are Galois equivariant on
separable-closure points. -/
theorem diagram_smul_affinePointsTarget {G H : GroupScheme (Spec (CommRingCat.of F))}
    (f : G ⟶ H) (σ : Γ) (x : G.affinePoints 𝔸) :
    σ • G.affinePointsTarget f 𝔸 x = G.affinePointsTarget f 𝔸 (σ • x) :=
  DFunLike.congr_fun (G.affinePointsTarget_naturality f (CommAlgCat.ofHom σ.toAlgHom)) x

/-- Galois orbits of points of a connected reductive group are locally constant. -/
theorem diagram_smul_locallyConstant {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) (x : G.affinePoints 𝔸) :
    IsLocallyConstant fun σ : Γ => σ • x := by
  have := hG.isAffineHom
  have := hG.smooth
  exact Langlands.Ngo.Counting.pointOrbit_locallyConstant F (SeparableClosure F) G x

end Field

section Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F

/-- A closed subgroup of the absolute Galois group containing the inertia
subgroup and the diagram Frobenius is everything. -/
theorem diagram_closedSubgroup_eq_top (S : Subgroup Γ) (hS : IsClosed (S : Set Γ))
    (hI : separableInertia F ≤ S) (hφ : diagramFrobenius F ∈ S) : S = ⊤ := by
  classical
  obtain ⟨hφd, -⟩ := (exists_fixedField_arithmeticFrobenius F).choose_spec
  set φ := (exists_fixedField_arithmeticFrobenius F).choose
  let ρ := AlgEquiv.restrictNormalHom (F := F) (K₁ := SeparableClosure F) (inertiaFixedField F)
  have hρc : Continuous ρ := InfiniteGalois.restrictNormalHom_continuous (inertiaFixedField F)
  have hρφ : ρ (diagramFrobenius F) = φ := φ.restrict_liftNormal (SeparableClosure F)
  have hcl : IsClosed ((S.map ρ : Subgroup (inertiaFixedField F ≃ₐ[F] inertiaFixedField F)) :
      Set (inertiaFixedField F ≃ₐ[F] inertiaFixedField F)) := by
    rw [Subgroup.coe_map]
    exact (hS.isCompact.image hρc).isClosed
  have htop : ∀ σ : inertiaFixedField F ≃ₐ[F] inertiaFixedField F, σ ∈ S.map ρ := by
    intro σ
    rw [← SetLike.mem_coe, ← hcl.closure_eq, mem_closure_iff_nhds]
    intro t ht
    have ht1 : (fun x => σ * x) ⁻¹' t ∈ 𝓝 (1 : inertiaFixedField F ≃ₐ[F] inertiaFixedField F) := by
      have hc : Continuous fun x : inertiaFixedField F ≃ₐ[F] inertiaFixedField F => σ * x :=
        continuous_const.mul continuous_id
      exact hc.continuousAt.preimage_mem_nhds (by simpa only [mul_one] using ht)
    obtain ⟨E', hE', hsub⟩ := (krullTopology_mem_nhds_one_iff F (inertiaFixedField F) _).mp ht1
    obtain ⟨n, hn⟩ := hφd E' hE' σ
    refine ⟨φ ^ n, ?_, ?_⟩
    · have h1 := hsub hn
      simpa only [Set.mem_preimage, mul_inv_cancel_left] using h1
    · rw [← hρφ, ← map_zpow]
      exact ⟨_, S.zpow_mem hφ n, rfl⟩
  rw [eq_top_iff]
  intro σ _
  obtain ⟨s, hs, hsσ⟩ := htop (ρ σ)
  have hker : s⁻¹ * σ ∈ ρ.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, hsσ, inv_mul_cancel]
  have hker' : s⁻¹ * σ ∈ separableInertia F := by
    rw [← fixingSubgroup_inertiaFixedField, ← IntermediateField.restrictNormalHom_ker]
    exact hker
  simpa using S.mul_mem hs (hI hker')

/-- The simply connected cover of the fixed group of a reference diagram is
quasi-split. -/
theorem DiagramReference.isQuasiSplit_cover (D : DiagramReference F) : IsQuasiSplit D.C := by
  let : HenselianLocalRing ↥𝒪[F] := Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer
  have : Finite (IsLocalRing.ResidueField ↥𝒪[F]) := inferInstanceAs (Finite 𝓀[F])
  obtain ⟨-, B, ib, hib⟩ := (henselianFiniteResidueQuasiSplit ↥𝒪[F] D.L.group D.redL).1
  have hgeo := hib.fieldPoint D.redL (Spec.algebraMap ↥𝒪[F] F)
  have hq : IsQuasiSplit D.L.genericFibre :=
    ⟨D.redL.isConnectedReductive_algebraMap _, _, _, hgeo⟩
  exact hq.of_iso D.L.genericIso.symm

end Local

/-- Regular Weyl transport and the realization of Weyl families give
compatible Galois transport for every matching pair. -/
theorem diagramMatchingTransport_of_inputs (hW : DiagramRegularWeylStatement.{0, v})
    (hR : DiagramWeylRealizationStatement) : DiagramMatchingTransportStatement.{v} := by
  intro F _ _ _ _ _ D hpin hreg
  dsimp only
  intro Z X B O gamma δ hratH hrat hcommH hcommG a g h hδ hgamma
  obtain ⟨hcomap, hfibre, hRW⟩ := hW hpin hreg O
  have hadθ : ∀ y, B.ad O.δ y =
      D.G.affinePointsTarget D.θ.asIso.hom (CommAlgCat.of F (SeparableClosure F)) y :=
    fun y => DFunLike.congr_fun O.action y
  have hθ : ∀ (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) x,
      σ • B.ad O.δ x = B.ad O.δ (σ • x) := by
    intro σ x
    rw [hadθ, hadθ]
    exact diagram_smul_affinePointsTarget _ σ x
  have hθv : ∀ x, B.ad O.δ
      (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) (CommAlgCat.of F (SeparableClosure F)) x) =
      D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) (CommAlgCat.of F (SeparableClosure F)) x := by
    intro x
    have e : (D.p ≫ D.i ≫ D.incl) ≫ D.θ.asIso.hom = D.p ≫ D.i ≫ D.incl := by
      rw [Category.assoc, Category.assoc, D.neutral.comp_eq]
    rw [hadθ, ← DiagramGeometricClassProof.affinePointsTarget_comp, e]
  have : Infinite (SeparableClosure F) := DiagramGeometricClassProof.infinite_separableClosure
  have hjc : Subgroup.centralizer
      ((affinePointsTarget D.U.toGrp D.u (CommAlgCat.of F (SeparableClosure F))).range :
        Set (D.H.affinePoints (CommAlgCat.of F (SeparableClosure F)))) ≤
      (affinePointsTarget D.U.toGrp D.u (CommAlgCat.of F (SeparableClosure F))).range := by
    intro x hx
    exact DiagramGeometricClassProof.mem_range_of_commute D.redH D.u D.maxU x
      (fun z => (Subgroup.mem_centralizer_iff.mp hx _ ⟨z, rfl⟩).symm)
  obtain ⟨c, hc⟩ := matchingTransport_core
    (D.C.affinePointsTarget (D.p ≫ D.i ≫ D.incl) (CommAlgCat.of F (SeparableClosure F)))
    (affinePointsTarget D.T.toGrp D.t (CommAlgCat.of F (SeparableClosure F)))
    (affinePointsTarget D.U.toGrp D.u (CommAlgCat.of F (SeparableClosure F)))
    (diagramExtensionPoints D.ξ)
    (affinePointsTarget D.R.toGrp D.r (CommAlgCat.of F (SeparableClosure F))).range
    B O.δ (separableInertia F) (diagramFrobenius F) Z.z.val
    (fun σ x => diagram_smul_affinePointsTarget _ σ x)
    (fun σ x => diagram_smul_affinePointsTarget _ σ x)
    (fun σ x => diagram_smul_affinePointsTarget _ σ x)
    hθ hθv
    (DiagramGeometricClassProof.affinePointsTarget_injective D.t D.maxT.2.1)
    (DiagramGeometricClassProof.affinePointsTarget_injective D.u D.maxU.2.1)
    hjc (diagram_smul_locallyConstant D.redG) (diagram_smul_locallyConstant D.redH)
    diagram_closedSubgroup_eq_top (fun τ hτ x => D.inertia ⟨τ, hτ⟩ x)
    D.weyl hcomap hfibre hRW
    (fun n hn h1 h2 => hR D.isQuasiSplit_cover D.r D.maxR n hn h1 h2)
    Z.center Z.centerH gamma δ hratH hrat hcommH hcommG a g h hδ hgamma
  exact ⟨c, hc⟩

end Langlands.Endoscopy.Weighted
