import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCentralDiagonal
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanEvenDescent
import Langlands.Endoscopy.Classical.TitsUnitary

/-! # Restricted roots on the central lattice of the classical matrix models -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive Langlands.Shimura Langlands.LinearLieGroup ClassicalTits ClassicalForm
open scoped _root_.Matrix
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance] linearTopology oddTopology symplecticTopology evenTopology

/-- Matrix data supplying actual root directions at the source of a path. -/
structure RootModel {κ : Kind} {n : ℕ} {K : Type*} [RCLike K]
    [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
    (L : Levi κ n) (S : ParabolicPair R) : Prop where
  level : AtLevel L S
  matrices : SplitMatrices L S
  entries : ClassicalEntries κ n R

namespace RootModel

variable {n : ℕ} {K : Type*} [RCLike K]

section General

variable {κ : Kind} [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S : ParabolicPair R} {L : Levi κ n}

theorem readsRoots (h : RootModel L S) : ReadsRoots L h.matrices.eval :=
  h.matrices.readsRoots h.entries

theorem regular (h : RootModel L S) (hs : L.Standard) :
    S.regularElement = h.matrices.eval L.level :=
  Subtype.ext (h.level.trans (h.matrices.coe_eval (ClassicalWeight.level_mem hs)).symm)

end General

section Linear

variable {L : Levi .linear n}

theorem linear [IsModuleTopology ℝ (Matrix (Fin n) (Fin n) K)]
    {A : RealReductiveGroup (Matrix (Fin n) (Fin n) K) (GeneralLinear n K)}
    (hu : A.toUnits = MonoidHom.id _) (hd : A.dagger = AlgebraInvolution.ofStar)
    {S : ParabolicPair A} (h : AtLevel L S) : RootModel L S := by
  refine ⟨h, h.split ?_ ?_ (fun e => by cases e), ClassicalEntries.linear hu⟩
  · have hall (X : Matrix (Fin n) (Fin n) K) : X ∈ A.lieAlgebra := by
      rw [RealReductiveGroup.mem_lieAlgebra]
      intro t
      rw [hu]
      exact ⟨expUnit _ (t • X), rfl⟩
    exact fun _ _ => hall _
  · have hdiag (d : Fin n → ℝ) :
        A.dagger (Matrix.diagonal fun i => algebraMap ℝ K (d i)) =
          Matrix.diagonal fun i => algebraMap ℝ K (d i) := by
      rw [hd]
      change (Matrix.diagonal fun i => algebraMap ℝ K (d i))ᴴ = _
      ext i j
      by_cases he : i = j <;> simp [he, Ne.symm, RCLike.algebraMap_eq_ofReal]
    exact fun y _ => hdiag (fun i => (exponent .linear y i : ℝ))

theorem unitary {S : ParabolicPair (unitaryReal n)}
    (hg : L.galois = ClassicalTits.Unitary.descent n) (h : AtLevel L S) : RootModel L S := by
  refine ⟨h, h.of_form (unitaryLie n) ?_ (fun e => by cases e), ClassicalEntries.unitary n⟩
  intro y hy i
  have he := congrFun hy.1 i
  rw [hg] at he
  change -y i.rev = y i at he
  change Fin n at i
  change exponent .linear y i.rev = -exponent .linear y i
  rw [linear_exponent y i.rev, linear_exponent y i]
  exact (neg_eq_iff_eq_neg.mp he)

end Linear

open SplitBC (Mat)

theorem odd [IsModuleTopology ℝ (Mat .oddSO n K)]
    {hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat .oddSO n K)).IsPositive}
    {S : ParabolicPair (bcGroup .oddSO n K hp)} {L : Levi .odd n}
    (h : AtLevel L S) : RootModel L S :=
  ⟨h, h.of_form (bcLie .oddSO n K hp)
    (fun y _ i => BC.Transporter.exp_rev (b := .oddSO) y i) (fun e => by cases e),
    ClassicalEntries.odd n K hp⟩

theorem symplectic [IsModuleTopology ℝ (Mat .sp n K)]
    {hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (Mat .sp n K)).IsPositive}
    {S : ParabolicPair (bcGroup .sp n K hp)} {L : Levi .symplectic n}
    (h : AtLevel L S) : RootModel L S :=
  ⟨h, h.of_form (bcLie .sp n K hp)
    (fun y _ i => BC.Transporter.exp_rev (b := .sp) y i) (fun e => by cases e),
    ClassicalEntries.symplectic n K hp⟩

section Even

variable {m : ℕ} {s : Bool} {L : Levi .even (m + 1)}

theorem even_opposite (hg : s = false → L.galois = swapLast (m + 1))
    (y : ClassicalTits.Lattice (m + 1)) (hy : y ∈ L.splitCenter) (i : Coord .even (m + 1)) :
    exponent .even y (evenPerm m s i) = -exponent .even y i := by
  cases s
  · let M : Levi .even (m + 1) := { L with level := y }
    have hm : EvenLift.Descends M := ⟨hg rfl, hy.1⟩
    have he := EvenLift.nonsplitDual hm i
    exact neg_injective (show -exponent .even y (evenPerm m false i) =
      - -exponent .even y i from he)
  · exact ClassicalTits.Even.BasedTransport.rev_exp y i

variable [IsModuleTopology ℝ (evenMat m K)]
  {hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive}

theorem orthogonal {S : ParabolicPair (evenModel m s K hp).full}
    (hg : s = false → L.galois = swapLast (m + 1)) (h : AtLevel L S) : RootModel L S :=
  ⟨h, h.of_form (orthogonalLie m s K hp) (even_opposite hg)
    (fun _ => ⟨rfl, rfl, evenPerm_cases m s⟩), ClassicalEntries.orthogonal m s K hp⟩

theorem special {S : ParabolicPair (specialGroup _ (evenModel m s K hp) rfl)}
    (hg : s = false → L.galois = swapLast (m + 1)) (h : AtLevel L S) : RootModel L S :=
  ⟨h, h.of_form (specialLie m s K hp) (even_opposite hg)
    (fun _ => ⟨rfl, rfl, evenPerm_cases m s⟩), ClassicalEntries.special m s K hp⟩

end Even

end RootModel

end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
