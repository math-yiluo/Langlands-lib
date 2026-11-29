import Langlands.AbelianScheme.CommutativeAffinenessCriterionStatement
import Langlands.AbelianScheme.FiniteFlatSubgroupQuotient
import Langlands.AlgebraicGeometry.PointedConnectedComponentGeometry
import Langlands.GroupScheme.CommutativeRosenlichtDichotomyStatement
import Langlands.GroupScheme.FppfQuotientTargetSmooth
import Langlands.GroupScheme.SmoothCommutativeSubgroupQuotient
import Langlands.GroupScheme.Torus.MultiplicativeTypeExtensionHelpers

/-! # The commutative affineness criterion from Rosenlicht's dichotomy -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open CategoryTheory.Limits (comp_zero)
open CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj

namespace Langlands.AbelianScheme

open GroupScheme

/-- The commutative variant of Rosenlicht's dichotomy implies the affineness criterion. -/
def CommutativeAffinenessFromRosenlichtStatement : Prop :=
  CommutativeRosenlichtDichotomyStatement.{u} → CommutativeAffinenessCriterionStatement.{u}

/-- Induction on smooth relative dimension using the smooth quotient by the
affine subgroup in the nonproper case. -/
theorem commutativeAffinenessCriterion_of_rosenlicht :
    CommutativeAffinenessFromRosenlichtStatement.{u} := by
  intro hdichotomy k _ _ G hG hqc hconn hzero
  have h : ∀ (n : ℕ) (L : CommGroupScheme (Spec (CommRingCat.of k))),
      SmoothOfRelativeDimension n L.X.hom → QuasiCompact L.X.hom → ConnectedSpace L.X.left →
      (∀ (A : AbelianScheme (Spec (CommRingCat.of k))) (f : L ⟶ A.toCommGroupScheme), f = 0) →
      IsAffineHom L.X.hom := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro L hn hLqc hLconn hLzero
      let : SmoothOfRelativeDimension n L.X.hom := hn
      let : Smooth L.X.hom := SmoothOfRelativeDimension.smooth n L.X.hom
      let : QuasiCompact L.X.hom := hLqc
      let : ConnectedSpace L.X.left := hLconn
      by_cases hproper : IsProper L.X.hom
      · let A : AbelianScheme (Spec (CommRingCat.of k)) :=
          { toCommGroupScheme := L
            proper := hproper
            geometricallyConnected :=
              Langlands.AlgebraicGeometry.geometricallyConnected_of_connected_isAlgClosed L.X.hom }
        have hid := congrArg (fun f : L ⟶ L => CommGroupScheme.hom f) (hLzero A (𝟙 L))
        change 𝟙 L.X.left = L.X.hom ≫ η[L.X].left at hid
        let e : L.X.left ≅ Spec (CommRingCat.of k) :=
          ⟨L.X.hom, η[L.X].left, hid.symm, η[L.X].w⟩
        have : IsIso L.X.hom := e.isIso_hom
        infer_instance
      · obtain ⟨N, i, d, hi, haff, _, hd⟩ := hdichotomy k L inferInstance hLqc hLconn hproper
        let : SmoothOfRelativeDimension (d + 1) N.X.hom := hd
        let : IsAffineHom N.X.hom := haff
        have : IsClosedImmersion i.hom.hom.left := hi
        have : Mono i.hom.hom := Over.mono_of_mono_left _
        obtain ⟨Q, q, hsep, hQft, hQqc, _, hq⟩ :=
          exists_smooth_quotient_of_isCommMonObj i hi
            (SmoothOfRelativeDimension.smooth (d + 1) N.X.hom)
        have : IsSeparated Q.X.hom := hsep
        let : LocallyOfFiniteType Q.X.hom := hQft
        let : QuasiCompact Q.X.hom := hQqc
        let : Smooth Q.X.hom := hq.smooth_target
        let : Surjective q.hom.hom.left := hq.2.1
        let : Flat q.hom.hom.left := hq.1
        have : QuasiCompact q.hom.hom.left := by
          have : QuasiCompact (q.hom.hom.left ≫ Q.X.hom) := by
            rw [Over.w]
            infer_instance
          exact QuasiCompact.of_comp _ Q.X.hom
        let : ConnectedSpace Q.X.left :=
          q.hom.hom.left.surjective.connectedSpace q.hom.hom.left.continuous
        have : Epi (q.hom.hom ⊗ₘ q.hom.hom) := epi_tensorHom_of_flat_surjective q.hom.hom
        let Qc : CommGroupScheme (Spec (CommRingCat.of k)) :=
          { toGrp := Q, comm := isCommMonObj_of_epi_tensorHom q }
        obtain ⟨m, hm⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
          Q.X.left _ Q.X.hom inferInstance inferInstance
        let : SmoothOfRelativeDimension m Q.X.hom := hm
        have : SmoothOfRelativeDimension (d + 1) q.hom.hom.left :=
          hq.smoothOfRelativeDimension_of_kernel (z := i) ⟨inferInstance, rfl⟩ hd
        have hadd : SmoothOfRelativeDimension (d + 1 + m) L.X.hom := by
          rw [← Over.w q.hom.hom]
          infer_instance
        have hdim : n = d + 1 + m := RelativeRoot.relativeDimension_eq L.X.hom hn hadd
        have hlt : m < n := by omega
        have hQzero (B : AbelianScheme (Spec (CommRingCat.of k)))
            (f : Qc ⟶ B.toCommGroupScheme) : f = 0 := by
          let g := CommGroupScheme.groupHom f
          have hcomp : q ≫ g = 0 := hLzero B (Additive.ofMul (q ≫ g))
          have hg : g = 0 := by
            apply Grp.hom_ext
            apply Over.OverMorphism.ext
            apply (cancel_epi q.hom.hom.left).mp
            change (q ≫ g).hom.hom.left = (q ≫ 0).hom.hom.left
            rw [hcomp, comp_zero]
          exact congrArg Additive.ofMul hg
        have : IsAffineHom Q.X.hom := ih m hlt Qc hm hQqc inferInstance hQzero
        exact (hq.affine_finiteType_source i).1
  obtain ⟨n, hn⟩ := Langlands.AlgebraicGeometry.smoothConnectedRelativeDimension
    G.X.left _ G.X.hom hG hconn
  exact h n G hn hqc hconn hzero

end Langlands.AbelianScheme
