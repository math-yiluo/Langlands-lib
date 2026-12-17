import Langlands.GroupScheme.Loop.PicardKernelModel
import Langlands.GroupScheme.Loop.KernelDimension
import Langlands.GroupScheme.Loop.ColengthComposition

/-! # Dimension of a kernel by comparison with a common model -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands

variable {K : Type u} [Field K] [IsAlgClosed K]

namespace IndSchemePresentation

/-- Zero-dimensional finite type stages over an algebraically closed
ground field admit only constant families on integral affine tests. -/
theorem constantOnDomains_of_dim_le_zero {F : CommAlgCat.{u} K ⥤ Type v}
    (P : IndSchemePresentation (k := CommRingCat.of K) F) (ht : P.FiniteType)
    (hd : P.dim ≤ 0) : ConstantOnDomains F := by
  apply P.constantOnDomains_of_fields
  intro L _ _ _ x
  obtain ⟨n, t, rfl⟩ := P.exhaustive _ x
  let Y := P.X n
  have hl : LocallyOfFiniteType Y.hom := (ht n).1
  have hn : IsLocallyNoetherian Y.left := LocallyOfFiniteType.isLocallyNoetherian Y.hom
  have : IsLocallyArtinian Y.left := IsLocallyArtinian.of_topologicalKrullDim_le_zero
    ((le_iSup (fun m => topologicalKrullDim (P.X m).left) n).trans hd)
  obtain ⟨⟨z, a⟩, ha⟩ := (Scheme.SpecToEquivOfField L Y.left).symm.surjective t.left
  change Spec.map a ≫ Y.left.fromSpecResidueField z = t.left at ha
  have hz : IsClosed ({z} : Set Y.left) := isClosed_discrete _
  let s : (algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K K)) ⟶ Y :=
    Over.homMk (pointOfClosedPoint Y.hom z hz) (by
      exact (pointOfClosedPoint_comp Y.hom z hz).trans (by
        rw [algSpec_obj_hom, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]))
  refine ⟨P.points n _ s, ?_⟩
  rw [P.natural]
  apply congrArg (P.points n _)
  apply Over.OverMorphism.ext
  rw [Over.comp_left]
  change ((algSpec (CommRingCat.of K)).obj (op (CommAlgCat.of K L))).hom ≫
    pointOfClosedPoint Y.hom z hz = t.left
  rw [← Over.w t, ← ha]
  change ((Spec.map a ≫ Y.left.fromSpecResidueField z) ≫ Y.hom) ≫
    pointOfClosedPoint Y.hom z hz = _
  rw [Category.assoc (Spec.map a), ← SpecMap_residueFieldIsoBase_inv Y.hom z hz,
    pointOfClosedPoint, Category.assoc,
    ← Category.assoc (Spec.map (residueFieldIsoBase Y.hom z hz).inv)
      (Spec.map (residueFieldIsoBase Y.hom z hz).hom),
    ← Spec.map_comp, Iso.hom_inv_id, Spec.map_id, Category.id_comp]

end IndSchemePresentation

namespace GroupScheme.Loop

variable {J H N : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  [IsCommMonObj J.X] [IsCommMonObj H.X] [IsCommMonObj N.X]
  [IsAffineHom J.X.hom] [IsAffineHom H.X.hom] [IsAffineHom N.X.hom]
  [Smooth J.X.hom] [Smooth H.X.hom] [Smooth N.X.hom]

local notation "κ" => CommRingCat.of K
local notation "η" => Spec.algebraMap (PowerSeries K) (LaurentSeries K)

/-- A model mapping to one with zero-dimensional Picard group has
dimension given by the relative Lie colength. -/
theorem dim_eq_lieColength (hk : PicardKernelStatement.{u}) (g : H ⟶ N)
    (hg : IsIso ((baseChange η).map g))
    (P : IndSchemePresentation (k := κ) (grassmannian H))
    (U : IndSchemePresentation (k := κ) (grassmannian N)) (ht : U.FiniteType) (hd : U.dim ≤ 0) :
    P.dim = (↑(lieColength g) : WithBot ℕ∞) := by
  obtain ⟨D, hD⟩ := PicardKernelModel.exists_of_kernel hg hk
  exact (D.presentation.dim_eq (picardLaw (k := κ) N) (isLoopMap_mapGroupOfTwists g) hg
    fieldCosetComparison P U (U.constantOnDomains_of_dim_le_zero ht hd)).trans hD

/-- Compute the relative Lie colength by mapping both integral models
to one with zero-dimensional Picard group. -/
theorem lieColength_of_dim (hk : PicardKernelStatement.{u}) (f : J ⟶ H) (g : H ⟶ N)
    (hf : IsIso ((baseChange η).map f)) (hg : IsIso ((baseChange η).map g))
    (P : IndSchemePresentation (k := κ) (grassmannian J))
    (Q : IndSchemePresentation (k := κ) (grassmannian H))
    (U : IndSchemePresentation (k := κ) (grassmannian N)) (ht : U.FiniteType) (hd : U.dim ≤ 0)
    (n r : ℕ) (hP : P.dim = (↑(↑(n + r) : ℕ∞) : WithBot ℕ∞))
    (hQ : Q.dim = (↑(↑n : ℕ∞) : WithBot ℕ∞)) : lieColength f = ↑r := by
  have hfg : IsIso ((baseChange η).map (f ≫ g)) := by
    rw [Functor.map_comp]
    infer_instance
  have h₁ : lieColength (f ≫ g) = ↑(n + r) :=
    WithBot.coe_injective ((dim_eq_lieColength hk (f ≫ g) hfg P U ht hd).symm.trans hP)
  have h₂ : lieColength g = ↑n :=
    WithBot.coe_injective ((dim_eq_lieColength hk g hg Q U ht hd).symm.trans hQ)
  rw [lieColength_comp f g hg, h₂, Nat.cast_add, add_comm (↑n : ℕ∞) (↑r : ℕ∞)] at h₁
  exact ENat.add_left_injective_of_ne_top (ENat.natCast_ne_top n) h₁

end GroupScheme.Loop

end Langlands
