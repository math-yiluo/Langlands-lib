import Langlands.BaseChange.Unitary.IntegralBlockOrbit
import Langlands.Algebra.FiniteEtaleDomainCover
import Langlands.GroupScheme.RelativeLevi.BlockBorelCover
import Langlands.GroupScheme.RelativeLevi.InducedCenterProduct

/-! # Integral Borel pair and induced centre for a product of block groups -/

set_option autoImplicit false
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct CategoryTheory.MonObj
universe u

namespace Langlands.BaseChange.Unitary.IntegralBlockProduct

open GroupScheme BlockPointModel Langlands.Algebra.SeparableTensor

variable {A : Type u} [CommRing A] {n : ℕ} {I : Type u} [Finite I] (D : I → IntegralBlockOrbit A n)

abbrev ambient := GroupScheme.pi (fun i => (D i).ambient)
abbrev triangular := GroupScheme.pi (fun i => (D i).triangular)

def diag : CommGroupScheme (Spec (CommRingCat.of A)) where
  toGrp := GroupScheme.pi (fun i => ((D i).diag n).toGrp)
  comm := (isCommMonObj_iff_isMulCommutative _).2 fun V =>
    { is_comm := ⟨fun x y => (piPointsEquiv (fun i => ((D i).diag n).toGrp) V).injective
        (by rw [map_mul, map_mul, mul_comm])⟩ }

def incl : (diag D).toGrp ⟶ triangular D :=
  Limits.Pi.map (f := fun i => ((D i).diag n).toGrp) (g := fun i => (D i).triangular) (fun i => (D i).incl)

def embed : triangular D ⟶ ambient D :=
  Limits.Pi.map (f := fun i => (D i).triangular) (g := fun i => (D i).ambient) (fun i => (D i).embed)

def proj : triangular D ⟶ (diag D).toGrp :=
  Limits.Pi.map (f := fun i => (D i).triangular) (g := fun i => ((D i).diag n).toGrp) (fun i => (D i).proj)

abbrev ambientπ (i : I) := Limits.Pi.π (fun j => (D j).ambient) i
abbrev triangularπ (i : I) := Limits.Pi.π (fun j => (D j).triangular) i
abbrev diagπ (i : I) := Limits.Pi.π (fun j => ((D j).diag n).toGrp) i

theorem incl_π (i : I) : incl D ≫ triangularπ D i = diagπ D i ≫ (D i).incl :=
  Limits.Pi.map_π _ i

theorem embed_π (i : I) : embed D ≫ ambientπ D i = triangularπ D i ≫ (D i).embed :=
  Limits.Pi.map_π _ i

theorem proj_π (i : I) : proj D ≫ diagπ D i = triangularπ D i ≫ (D i).proj :=
  Limits.Pi.map_π _ i

private theorem product_π {X : Scheme.{u}} (G : I → GroupScheme X) {J : Type} (e : J ≃ I) :
    IsPointProduct (G := GroupScheme.pi G) (F := fun j => G (e j)) (fun j => Limits.Pi.π G (e j)) := by
  intro V
  exact ((piPointsEquiv G V).toEquiv.trans
    (Equiv.piCongrLeft' (fun j => V ⟶ (G j).X) e.symm)).bijective

variable [IsDomain A] [IsIntegrallyClosed A]

/-- A single finite étale domain splitting both kinds of algebras from all factors. -/
theorem exists_split : ∃ (S : Type u) (_ : CommRing S) (_ : Algebra A S) (_ : IsDomain S)
    (_ : Module.Finite A S) (_ : Algebra.Etale A S), Function.Injective (algebraMap A S) ∧
    (∀ i, Algebra.IsFiniteSplit S (S ⊗[A] (D i).E (D i).i)) ∧
    (∀ i, Algebra.IsFiniteSplit S (S ⊗[A] (D i).R)) := by
  let B : I ⊕ I → CommAlgCat.{u} A := Sum.elim (fun i => CommAlgCat.of A ((D i).E (D i).i))
    (fun i => CommAlgCat.of A (D i).R)
  have : ∀ i, Module.Finite A (B i) := by
    rintro (i | i)
    · exact (D i).finite_base (D i).i
    · exact (D i).finite
  have : ∀ i, Module.Free A (B i) := by
    rintro (i | i)
    · exact (D i).free_base (D i).i
    · exact (D i).free
  have : ∀ i, Algebra.Etale A (B i) := by
    rintro (i | i)
    · exact (D i).etale_base (D i).i
    · exact (D i).etale
  let C := Langlands.Algebra.FiniteEtaleSplitCover.domainCover A (fun i => ↥(B i))
  exact ⟨C.S, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    FaithfulSMul.algebraMap_injective A C.S, fun i => C.split (.inl i), fun i => C.split (.inr i)⟩

private theorem composite_square {X : Scheme.{u}} {G H T G' H' T' : GroupScheme X}
    {t : T ⟶ H} {p : H ⟶ G} {t' : T' ⟶ H'} {p' : H' ⟶ G'}
    {π : G ⟶ G'} {ρ : H ⟶ H'} {τ : T ⟶ T'}
    (ht : t ≫ ρ = τ ≫ t') (hp : p ≫ π = ρ ≫ p') : (t ≫ p) ≫ π = τ ≫ t' ≫ p' := by
  rw [Category.assoc, hp, ← Category.assoc, ht, Category.assoc]

set_option maxHeartbeats 2000000 in
/-- The product diagram has an étale cover by split block presentations. -/
def cover : BlockBorelCover (T := diag D) (incl D ≫ embed D) (embed D) (proj D) := by
  apply Classical.choice
  obtain ⟨S, _, _, _, _, _, hs, he, hr⟩ := exists_split D
  let b := algebraBaseMap A S
  let L := Fin (Nat.card I)
  let e : L ≃ I := (Finite.equivFin I).symm
  let J := fun j : L => Fin (Nat.card ((D (e j)).R →ₐ[A] S))
  have : Etale b := (HasRingHomProperty.Spec_iff (P := @Etale)).2
    (RingHom.etale_algebraMap.2 inferInstance)
  have : Surjective b :=
    ⟨(RingHom.finite_algebraMap.mpr (inferInstance : Module.Finite A S)).to_isIntegral.comap_surjective hs⟩
  refine ⟨{ R := CommRingCat.of S, b := b, J := Σ j, J j, n := n, factors := ?_ }⟩
  let F := GroupScheme.baseChange b
  refine ClosedFactors.product (J := J)
    (D := fun j => (CommGroupScheme.baseChange b).obj ((D (e j)).diag n))
    (t' := fun j => F.map ((D (e j)).incl ≫ (D (e j)).embed))
    (p' := fun j => F.map (D (e j)).embed) (δ' := fun j => F.map (D (e j)).proj)
    ((product_π (fun i => (D i).ambient) e).baseChange b)
    ((product_π (fun i => (D i).triangular) e).baseChange b)
    ((product_π (fun i => ((D i).diag n).toGrp) e).baseChange b) ?_ ?_ ?_ ?_
  · intro j
    have hcomp := composite_square (incl_π D (e j)) (embed_π D (e j))
    exact (F.map_comp _ _).symm.trans ((congrArg F.map hcomp).trans (F.map_comp _ _))
  · intro j
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (embed_π D (e j))).trans (F.map_comp _ _))
  · intro j
    exact (F.map_comp _ _).symm.trans ((congrArg F.map (proj_π D (e j))).trans (F.map_comp _ _))
  · intro j
    have := finite_maps_to_domain A (D (e j)).R S
    exact (D (e j)).factors hs (he _) (hr _) (Finite.equivFin _).symm

set_option maxHeartbeats 1000000 in
/-- The ambient field fibre has an induced scheme-theoretic centre. -/
theorem induced_center [Nonempty I] (k : Type u) [Field k] [Algebra A k] :
    ∃ (P : CommGroupScheme (Spec (CommRingCat.of k)))
      (z : P.toGrp ⟶ (GroupScheme.baseChange (Spec.algebraMap A k)).obj (ambient D)),
      IsInducedTorus P ∧ IsSchemeTheoreticCenter z := by
  obtain ⟨S, _, _, _, _, _, hs, he, hr⟩ := exists_split D
  let e := (Finite.equivFin I).symm
  have : Nonempty (Fin (Nat.card I)) := e.surjective.nonempty
  have h := (cover D).pair.1.isConnectedReductive_baseChange (Spec.algebraMap A k)
  have := h.isAffineHom
  have := h.smooth
  exact (product_π (fun i => (D i).ambient) e).induced_center_baseChange (Spec.algebraMap A k)
    (fun j => (D (e j)).scalars) (fun j => (D (e j)).scalarHom)
    (fun j => (D (e j)).induced k _) (fun j => (D (e j)).center_represented hs (he _) (hr _))

end Langlands.BaseChange.Unitary.IntegralBlockProduct
