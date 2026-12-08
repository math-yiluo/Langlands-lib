import Langlands.Cohomology.ArtinComparison.ComplexModuleMorphisms
import Langlands.Cohomology.ArtinComparison.FiniteLocallyFreeKernels
import Mathlib.LinearAlgebra.Matrix.Basis

/-! # Coordinates of sections in local frames, and their analytification -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace SheafOfModules Matrix
open scoped Kronecker

namespace Langlands.Cohomology.ArtinComparison.LocalFrame

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

section Frames

variable {X : TopCat.{0}} {S : X.Sheaf RingCat.{0}} {M : SheafOfModules.{0} S}
  {U V W : Opens X} {ι : Type} [Fintype ι]

def frameBasis (b : free ι ≅ M.over U) (hV : V ≤ U) :
    Module.Basis ι (S.obj.obj (op V)) (M.val.obj (op V)) :=
  freeSectionsBasis b (op (Over.mk (homOfLE hV)))

theorem frameBasis_restrict (b : free ι ≅ M.over U) (hV : V ≤ U) (hW : W ≤ V)
    (j : ι) : M.val.map (homOfLE hW).op (frameBasis b hV j) = frameBasis b (hW.trans hV) j := by
  let i : Over.mk (homOfLE (hW.trans hV)) ⟶ Over.mk (homOfLE hV) := Over.homMk (homOfLE hW)
  have h := PresheafOfModules.naturality_apply (ιFree j ≫ b.hom).val i.op
    (1 : S.obj.obj (op V))
  have hone : (unit (S.over U)).val.map i.op (1 : S.obj.obj (op V)) =
      (1 : S.obj.obj (op W)) :=
    PresheafOfModules.unit_map_one (S.over U).obj i.op
  rw [hone] at h
  unfold frameBasis
  erw [freeSectionsBasis_apply b (op (Over.mk (homOfLE hV))) j,
    freeSectionsBasis_apply b (op (Over.mk (homOfLE (hW.trans hV)))) j]
  exact h.symm

/-- The morphism `free ι ⟶ M.over U` sending the `j`-th basis section to the restrictions
of `s j`. -/
def sectionsHom (s : ι → M.val.obj (op U)) : free ι ⟶ M.over U :=
  (M.over U).freeHomEquiv.symm fun j ↦ overSectionOfElement (s j)

theorem sectionsHom_app_basis (s : ι → M.val.obj (op U)) (W : (Over U)ᵒᵖ) (j : ι) :
    (sectionsHom s).val.app W (freeSectionsBasis (Iso.refl (free ι)) W j) =
      M.val.map W.unop.hom.op (s j) := by
  have h := unitHomEquiv_symm_freeHomEquiv_apply (sectionsHom s) j
  rw [show (M.over U).freeHomEquiv (sectionsHom s) j = overSectionOfElement (s j) from
    congrFun ((M.over U).freeHomEquiv.apply_symm_apply _) j] at h
  erw [freeSectionsBasis_apply]
  change (ιFree j ≫ sectionsHom s).val.app W (1 : (S.over U).obj.obj W) = _
  erw [← h, ← (M.over U).unitHomEquiv_apply_coe, Equiv.apply_symm_apply]
  rfl

/-- Sections over `U` whose restrictions form a basis over every smaller open give a
trivialization of `M` on `U`. -/
def ofSections (s : ι → M.val.obj (op U))
    (hs : ∀ (W : Opens X) (hW : W ≤ U), Function.Bijective
      fun c : ι → S.obj.obj (op W) ↦ ∑ j, c j • M.val.map (homOfLE hW).op (s j)) :
    free ι ≅ M.over U :=
  (fullyFaithfulForget _).preimageIso <| PresheafOfModules.isoMk
    (fun W ↦ (LinearEquiv.ofBijective ((sectionsHom s).val.app W).hom (by
      let b := freeSectionsBasis (Iso.refl (free (R := S.over U) ι)) W
      rw [← Function.Bijective.of_comp_iff _ b.equivFun.symm.bijective]
      have h : (⇑((sectionsHom s).val.app W).hom ∘ ⇑b.equivFun.symm) =
          fun c : ι → S.obj.obj (op W.unop.left) ↦
            ∑ j, c j • M.val.map (homOfLE (leOfHom W.unop.hom)).op (s j) := by
        funext c
        rw [Function.comp_apply, Module.Basis.equivFun_symm_apply, map_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [map_smul]
        exact congrArg (c j • ·) (sectionsHom_app_basis s W j)
      rw [h]
      exact hs W.unop.left (leOfHom W.unop.hom))).toModuleIso)
    fun {_ _} i ↦ (sectionsHom s).val.naturality i

theorem ofSections_hom (s : ι → M.val.obj (op U))
    (hs : ∀ (W : Opens X) (hW : W ≤ U), Function.Bijective
      fun c : ι → S.obj.obj (op W) ↦ ∑ j, c j • M.val.map (homOfLE hW).op (s j)) :
    (ofSections s hs).hom = sectionsHom s := by
  apply (fullyFaithfulForget _).map_injective
  unfold ofSections
  erw [Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.map_preimage]

theorem frameBasis_ofSections (s : ι → M.val.obj (op U))
    (hs : ∀ (W : Opens X) (hW : W ≤ U), Function.Bijective
      fun c : ι → S.obj.obj (op W) ↦ ∑ j, c j • M.val.map (homOfLE hW).op (s j))
    (hV : V ≤ U) (j : ι) :
    frameBasis (ofSections s hs) hV j = M.val.map (homOfLE hV).op (s j) := by
  have h := sectionsHom_app_basis s (op (Over.mk (homOfLE hV))) j
  unfold frameBasis
  erw [freeSectionsBasis_apply] at h ⊢
  rw [ofSections_hom]
  exact h

end Frames

theorem basis_repr_semilinear {A B M N ι : Type} [Semiring A] [Semiring B]
    [AddCommMonoid M] [AddCommMonoid N] [Module A M] [Module B N] [Fintype ι]
    {f : A →+* B} (b : Module.Basis ι A M) (c : Module.Basis ι B N) (l : M →ₛₗ[f] N)
    (hl : ∀ j, l (b j) = c j) (x : M) (j : ι) : c.repr (l x) j = f (b.repr x j) := by
  classical
  calc
    c.repr (l x) j = c.repr (l (∑ k, b.repr x k • b k)) j := by rw [b.sum_repr]
    _ = f (b.repr x j) := by
      simp only [map_sum, map_smulₛₗ, hl, Module.Basis.repr_self, Finsupp.finsetSum_apply,
        Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
        RingHom.id_apply]
      rw [Finset.sum_eq_single j]
      · simp
      · intro k _ hkj
        simp [hkj]
      · simp

theorem frameBasis_repr_restrict {X : TopCat.{0}} {S : X.Sheaf RingCat.{0}}
    {M : SheafOfModules.{0} S}
    {U V W : Opens X} {ι : Type} [Fintype ι] (b : free ι ≅ M.over U)
    (hV : V ≤ U) (hW : W ≤ V) (x : M.val.obj (op V)) (j : ι) :
    (frameBasis b (hW.trans hV)).repr (M.val.map (homOfLE hW).op x) j =
      S.obj.map (homOfLE hW).op ((frameBasis b hV).repr x j) :=
  basis_repr_semilinear (frameBasis b hV) (frameBasis b (hW.trans hV))
    (M.val.restrictₛₗ (homOfLE hW).op) (frameBasis_restrict b hV hW) x j

section FrameChanges

variable {X : TopCat.{0}} {S : X.Sheaf CommRingCat.{0}}
  {M : SheafOfModules.{0} ((sheafCompose _ (forget₂ CommRingCat RingCat)).obj S)}
  {U U' U'' V W : Opens X} {ι κ κ' : Type} [Fintype ι] [Fintype κ] [Fintype κ']

def frameChange (b : free ι ≅ M.over U) (c : free κ ≅ M.over U')
    (h : W ≤ U) (k : W ≤ U') : Matrix ι κ (S.obj.obj (op W)) :=
  let e : Module.Basis ι (S.obj.obj (op W)) (M.val.obj (op W)) := frameBasis b h
  e.toMatrix (frameBasis c k)

theorem frameChange_self [DecidableEq ι] (b : free ι ≅ M.over U) (h : W ≤ U) :
    frameChange (S := S) b b h h = 1 :=
  Module.Basis.toMatrix_self (R := S.obj.obj (op W)) (frameBasis b h)

theorem frameChange_mul (b : free ι ≅ M.over U) (c : free κ ≅ M.over U')
    (d : free κ' ≅ M.over U'') (h : W ≤ U) (k : W ≤ U') (l : W ≤ U'') :
    frameChange (S := S) b c h k * frameChange (S := S) c d k l =
      frameChange (S := S) b d h l :=
  Module.Basis.toMatrix_mul_toMatrix (R := S.obj.obj (op W))
    (frameBasis b h) (frameBasis c k) (frameBasis d l)

theorem frameChange_restrict (b : free ι ≅ M.over U) (c : free κ ≅ M.over U')
    (h : V ≤ U) (k : V ≤ U') (l : W ≤ V) :
    (frameChange (S := S) b c h k).map (S.obj.map (homOfLE l).op).hom =
      frameChange (S := S) b c (l.trans h) (l.trans k) := by
  apply Matrix.ext
  intro i j
  change S.obj.map (homOfLE l).op ((frameBasis b h).repr (frameBasis c k j) i) =
    (frameBasis b (l.trans h)).repr (frameBasis c (l.trans k) j) i
  erw [← frameBasis_repr_restrict b h l, frameBasis_restrict c k l]

end FrameChanges

theorem map_kronecker {A B ι κ ι' κ' : Type} [Semiring A] [Semiring B]
    (f : A →+* B) (P : Matrix ι κ A) (Q : Matrix ι' κ' A) :
    (P ⊗ₖ Q).map f = P.map f ⊗ₖ Q.map f := by
  apply Matrix.ext
  intro i j
  exact f.map_mul _ _

section Analytification

variable {R : Over (Spec (.of ℂ))}

def analyticFrame {M : R.left.Modules} {U : R.left.Opens} {ι : Type}
    (b : free ι ≅ M.over U) :
    free ι ≅ ((complexModuleAnalytification R).obj M).over (complexZariskiOpen R U) :=
  pullbackFreeOverIso (complexAnalytificationRingMap R) U b (Iso.refl _)

theorem unit_frameBasis {M : R.left.Modules} {U V : R.left.Opens} {ι : Type} [Fintype ι]
    (b : free ι ≅ M.over U) (h : V ≤ U) (j : ι) :
    ((complexModuleAnalytificationAdjunction R).unit.app M).val.app (op V) (frameBasis b h j) =
      frameBasis (analyticFrame b) (complexZariskiOpen_mono R h) j := by
  unfold frameBasis
  erw [freeSectionsBasis_apply b (op (Over.mk (homOfLE h))) j,
    freeSectionsBasis_apply (analyticFrame b)
      (op (Over.mk (homOfLE (complexZariskiOpen_mono R h)))) j]
  have ht := (pullbackFreeOverIso_ι_apply (complexAnalytificationRingMap R) b (Iso.refl _)
    (homOfLE h) j).symm
  rw [Iso.refl_hom, Adjunction.homEquiv_id] at ht
  exact ht

theorem unit_frameBasis_repr {M : R.left.Modules} {U V : R.left.Opens} {ι : Type}
    [Fintype ι] (b : free ι ≅ M.over U) (h : V ≤ U) (x : M.val.obj (op V)) (j : ι) :
    (frameBasis (analyticFrame b) (complexZariskiOpen_mono R h)).repr
        (((complexModuleAnalytificationAdjunction R).unit.app M).val.app (op V) x) j =
      complexAnalytification R V ((frameBasis b h).repr x j) := by
  let unitAt := ((complexModuleAnalytificationAdjunction R).unit.app M).val.app (op V)
  let l : M.val.obj (op V) →ₛₗ[complexAnalytification R V]
      ((complexModuleAnalytification R).obj M).val.obj (op (complexZariskiOpen R V)) :=
    { toFun := unitAt
      map_add' := map_add unitAt.hom
      map_smul' := unitAt.hom.map_smul }
  exact basis_repr_semilinear (frameBasis b h)
    (frameBasis (analyticFrame b) (complexZariskiOpen_mono R h)) l (unit_frameBasis b h) x j

theorem frameChange_analytic {M : R.left.Modules} {U U' W : R.left.Opens}
    {ι κ : Type} [Fintype ι] [Fintype κ] (b : free ι ≅ M.over U) (c : free κ ≅ M.over U')
    (h : W ≤ U) (k : W ≤ U') :
    (frameChange (S := R.left.sheaf) b c h k).map (complexAnalytification R W) =
      frameChange (S := complexHolomorphicSheaf R) (analyticFrame b) (analyticFrame c)
        (complexZariskiOpen_mono R h) (complexZariskiOpen_mono R k) := by
  apply Matrix.ext
  intro i j
  change complexAnalytification R W ((frameBasis b h).repr (frameBasis c k j) i) =
    (frameBasis (analyticFrame b) (complexZariskiOpen_mono R h)).repr
      (frameBasis (analyticFrame c) (complexZariskiOpen_mono R k) j) i
  erw [← unit_frameBasis_repr b h, unit_frameBasis c k]

end Analytification

end Langlands.Cohomology.ArtinComparison.LocalFrame
