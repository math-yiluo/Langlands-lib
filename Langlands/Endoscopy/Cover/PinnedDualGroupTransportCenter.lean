import Langlands.Endoscopy.Cover.PinnedDualGroupTransport

/-! # The transport conjugator commutes with a common Weil section up to the centre

Two pinned isomorphisms that differ by an inner automorphism are equal. Consequently, for a
transport `IsTransport D D' g ω φ` and a common pinned Weil section `s` of `D` and `D'`, the
commutator `g⁻¹ s_w g s_w⁻¹` lies in `L.dual` and commutes with every matrix of `L.dual`.
-/

noncomputable section

universe u v w

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.SplitPinning.Iso

variable {k : Type u} [Field k] [Infinite k]
  {G H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {p : SplitPinning H} {p₀ : SplitPinning G}

/-- Two pinned isomorphisms `A B : p → p₀` that differ, on the rational points of the torus of
`p`, by conjugation with a rational point `x` are equal. The conjugation by `x` normalizes the
torus of `p₀`; its Weyl element preserves the base, so it is trivial, and then `A` and `B` have
the same torus isomorphism and the same matching of roots. -/
theorem eq_of_conj_torus {A B : p.Iso p₀} (x : rationalPoints G)
    (h : ∀ u : rationalPoints p.torus.toGrp,
      rationalPoints.map A.groupIso.hom (rationalPoints.map p.inclusion u) =
        x * rationalPoints.map B.groupIso.hom (rationalPoints.map p.inclusion u) * x⁻¹) :
    A = B := by
  have : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  set ρ : p₀.torus ≅ p₀.torus := B.torusIso.symm ≪≫ A.torusIso with hρ
  have hρpt : ∀ v : rationalPoints p₀.torus.toGrp,
      rationalPoints.map p₀.inclusion (rationalPoints.map (CommGroupScheme.groupHom ρ.hom) v) =
        x * rationalPoints.map p₀.inclusion v * x⁻¹ := by
    intro v
    have h1 := h (rationalPoints.map (CommGroupScheme.groupHom B.torusIso.inv) v)
    rw [A.map_inclusion, B.map_inclusion] at h1
    have h2 : rationalPoints.map (CommGroupScheme.groupHom B.torusIso.hom)
        (rationalPoints.map (CommGroupScheme.groupHom B.torusIso.inv) v) = v := by
      simp only [rationalPoints.map_apply]
      rw [Category.assoc, ← Grp.comp_hom_hom]
      change v ≫ (CommGroupScheme.groupHom (B.torusIso.inv ≫ B.torusIso.hom)).hom.hom = v
      rw [Iso.inv_hom_id]
      exact Category.comp_id v
    rw [h2] at h1
    rw [← h1]
    simp only [rationalPoints.map_apply, hρ, Iso.trans_hom, Iso.symm_hom]
    rw [Category.assoc]
    rfl
  have hN : IsNormalizingPoint p₀.inclusion x ρ := by
    apply Grp.hom_ext
    apply p₀.isSplitTorus.hom_ext_kpoints
    intro v
    have h3 := hρpt v
    simp only [rationalPoints.map_apply] at h3
    rw [Grp.comp_hom_hom, ← Category.assoc, comp_innerIso_hom, constantPoint_self,
      Grp.comp_hom_hom, ← Category.assoc, h3]
  obtain ⟨w, hw, hwχ⟩ := StarActionIndependence.exists_weyl_of_isNormalizingPoint p₀ hN
  have hidx : ∀ a, w.indexEquiv (B.indexEquiv a) = A.indexEquiv a := by
    intro a
    apply p₀.rootDatum.root.injective
    rw [← RootPairing.Hom.root_weightMap_apply _ _ _ w.toHom]
    rw [hwχ, ← B.root_eq a, ← A.root_eq a, characterLattice.congr_apply,
      characterLattice.congr_apply, hρ, Iso.trans_inv, Iso.symm_inv, Category.assoc,
      Iso.hom_inv_id_assoc]
  have hb : w ∈ p₀.basedRootDatumAut := by
    intro c
    obtain ⟨a, rfl⟩ := B.indexEquiv.surjective c
    rw [hidx, ← B.simple_iff, ← A.simple_iff]
  have hw1 : w = 1 := p₀.eq_one_of_weyl_of_based w hw hb
  have hχ : ∀ χ : characterLattice p₀.torus, ρ.inv ≫ χ = χ := by
    intro χ
    have h4 := hwχ χ
    rw [hw1] at h4
    exact h4.symm
  have ht : A.torusIso = B.torusIso := by
    ext1
    apply p₀.isSplitTorus.hom_ext_characters
    intro χ
    have h5 := hχ χ
    rw [hρ, Iso.trans_inv, Iso.symm_inv, Category.assoc] at h5
    have h6 := congrArg (fun f => A.torusIso.hom ≫ f) h5
    simp only [Iso.hom_inv_id_assoc] at h6
    exact h6.symm
  refine ext_torus_index ht (Equiv.ext fun a => ?_)
  rw [← hidx a, hw1]
  rfl

end Langlands.GroupScheme.SplitPinning.Iso

namespace Langlands.Endoscopy.Cover

open Langlands.GroupScheme LocalDuality TransferFactor Parameter Generic

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {I : Type v}
  {P : SplitPairing F K T I} {b b' : P.Base}
  {W : Type w} [Group W] {L : MatrixLGroup W}

namespace PinnedDualGroup

/-- Two pinned isomorphisms into the pinning of `D` whose matrices differ by conjugation with a
matrix of `L.dual` are equal. -/
theorem pinnedIso_eq_of_matrix_conj (D : PinnedDualGroup P b L) {b₁ : P.Base}
    {D₁ : PinnedDualGroup P b₁ L} {A B : D₁.pinning.Iso D.pinning} (z : L.dual)
    (h : ∀ y, D.matrix (rationalPoints.map A.groupIso.hom y) =
      z.val * D.matrix (rationalPoints.map B.groupIso.hom y) * z.val⁻¹) : A = B := by
  obtain ⟨x, hx⟩ : z.val ∈ (D.rep.rationalMatrix : rationalPoints D.group →* ComplexGL L.n).range := by
    rw [← D.dual_eq]
    exact z.property
  change D.matrix x = z.val at hx
  apply SplitPinning.Iso.eq_of_conj_torus x
  intro u
  apply D.matrix_injective
  rw [h, map_mul, map_mul, map_inv, hx]

variable {D : PinnedDualGroup P b L} {D' : PinnedDualGroup P b' L} {g : L.dual}
  {ω : P.weylGroup} {φ : D'.pinning.Iso D.pinning}
  [TopologicalSpace W] {q : W →ₜ* (K ≃ₐ[F] K)} {s : W → ComplexGL L.n}

/-- For a pinned Weil section `s` of `D` and a matrix `g` of `L.dual`, the commutator
`g⁻¹ s_w g s_w⁻¹` is a matrix of `L.dual`. -/
theorem _root_.Langlands.Endoscopy.Cover.IsPinnedWeilSection.commutator_mem (hs : IsPinnedWeilSection P b L q D s) (g : L.dual)
    (w : W) : g.val⁻¹ * s w * g.val * (s w)⁻¹ ∈ L.dual := by
  obtain ⟨θ, hθ, -⟩ := hs.pinned w
  obtain ⟨xg, hxg⟩ : g.val ∈
      (D.rep.rationalMatrix : rationalPoints D.group →* ComplexGL L.n).range := by
    rw [← D.dual_eq]
    exact g.property
  change D.matrix xg = g.val at hxg
  have h1 : g.val⁻¹ * s w * g.val * (s w)⁻¹ =
      g.val⁻¹ * D.matrix (rationalPoints.map θ.groupIso.hom xg) := by
    rw [hθ, hxg]
    group
  rw [h1]
  refine L.dual.mul_mem (L.dual.inv_mem g.property) ?_
  rw [D.dual_eq]
  exact ⟨_, rfl⟩

namespace IsTransport

/-- Langlands–Shelstad §2.6.1: for a transport `IsTransport D D' g ω φ` and a common pinned Weil
section `s`, the commutator `g⁻¹ s_w g s_w⁻¹` commutes with every matrix of `L.dual`. The pinned
isomorphisms `φ ∘ θ'_w` and `θ_w ∘ φ`, for the automorphisms `θ_w`, `θ'_w` realizing `Int(s_w)`
on the two pinnings, differ by conjugation with this commutator, so they are equal. -/
theorem commute_commutator (h : IsTransport D D' g ω φ) (hs : IsPinnedWeilSection P b L q D s)
    (hs' : IsPinnedWeilSection P b' L q D' s) (w : W) (y : L.dual) :
    Commute (g.val⁻¹ * s w * g.val * (s w)⁻¹) y.val := by
  obtain ⟨θ, hθ, -⟩ := hs.pinned w
  obtain ⟨θ', hθ', -⟩ := hs'.pinned w
  set z : L.dual := ⟨_, hs.commutator_mem g w⟩ with hz
  have key : ∀ x', D.matrix (rationalPoints.map (θ'.trans φ).groupIso.hom x') =
      z.val * D.matrix (rationalPoints.map (φ.trans θ).groupIso.hom x') * z.val⁻¹ := by
    intro x'
    have e1 : rationalPoints.map (θ'.trans φ).groupIso.hom x' =
        rationalPoints.map φ.groupIso.hom (rationalPoints.map θ'.groupIso.hom x') := by
      simp only [SplitPinning.Iso.trans, Iso.trans_hom, rationalPoints.map_apply,
        Grp.comp_hom_hom, Category.assoc]
    have e2 : rationalPoints.map (φ.trans θ).groupIso.hom x' =
        rationalPoints.map θ.groupIso.hom (rationalPoints.map φ.groupIso.hom x') := by
      simp only [SplitPinning.Iso.trans, Iso.trans_hom, rationalPoints.map_apply,
        Grp.comp_hom_hom, Category.assoc]
    have e3 := h.matrix_eq (rationalPoints.map θ'.groupIso.hom x')
    rw [hθ', h.matrix_eq x'] at e3
    have e4 : D.matrix (rationalPoints.map φ.groupIso.hom (rationalPoints.map θ'.groupIso.hom x')) =
        g.val⁻¹ * s w * g.val * D.matrix (rationalPoints.map φ.groupIso.hom x') * g.val⁻¹ *
          (s w)⁻¹ * g.val := by
      calc _ = g.val⁻¹ * (g.val * D.matrix (rationalPoints.map φ.groupIso.hom
              (rationalPoints.map θ'.groupIso.hom x')) * g.val⁻¹) * g.val := by group
        _ = _ := by rw [← e3]; group
    rw [e1, e2, e4, hθ, hz]
    group
  have hAB := pinnedIso_eq_of_matrix_conj D z key
  obtain ⟨xy, hxy⟩ : y.val ∈
      (D.rep.rationalMatrix : rationalPoints D.group →* ComplexGL L.n).range := by
    rw [← D.dual_eq]
    exact y.property
  change D.matrix xy = y.val at hxy
  obtain ⟨x', hx'⟩ : ∃ x', rationalPoints.map (φ.trans θ).groupIso.hom x' = xy :=
    ⟨rationalPoints.map (φ.trans θ).groupIso.inv xy, by
      simp only [rationalPoints.map_apply, Category.assoc, ← Grp.comp_hom_hom, Iso.inv_hom_id,
        Grp.id_hom_hom, Category.comp_id]⟩
  have h1 := key x'
  rw [hAB, hx', hxy] at h1
  change z.val * y.val = y.val * z.val
  calc z.val * y.val = z.val * y.val * z.val⁻¹ * z.val := by group
    _ = y.val * z.val := by rw [← h1]

end IsTransport

end PinnedDualGroup

end Langlands.Endoscopy.Cover
