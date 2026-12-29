import Langlands.Endoscopy.Weighted.TorsionCoordinates
import Langlands.Endoscopy.Weighted.TorsionCoordinatesAxis
import Langlands.Endoscopy.Weighted.DiagramIntegralChamberProof
import Langlands.Endoscopy.LocalDuality.PinnedCentre
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Proof of the existence of an unramified torus position with adjoint coordinates -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.Weighted.Unramified

open GroupScheme CharZeroLocalField Langlands.Geometry.Building LocalGalois.Separable
open GaloisPointComparison GaloisPoint LocalDuality
open TorsionCoordinatesTorus TorsionCoordinatesConjugator TorsionCoordinatesAxis

namespace TorsionCoordinatesProof

/-- A torus isomorphism as an isomorphism of the underlying group schemes. -/
def torusGroupIso {S : Scheme} {T T' : CommGroupScheme S} (e : T ≅ T') :
    T.toGrp ≅ T'.toGrp where
  hom := CommGroupScheme.groupHom e.hom
  inv := CommGroupScheme.groupHom e.inv
  hom_inv_id := congrArg Additive.toMul e.hom_inv_id
  inv_hom_id := congrArg Additive.toMul e.inv_hom_id

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

local notation "Ω" => SeparableClosure F
local notation "Γ" => SeparableClosure F ≃ₐ[F] SeparableClosure F
local notation "A" => CommAlgCat.of F (SeparableClosure F)

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
/-- When the Galois action on the root datum of Galois pinning data is the star action, the
Galois action on characters permutes the simple roots. -/
theorem galois_mem_simpleRoots {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F Ω G)
    (hgal : ∀ σ, d.galoisAction σ = (pinningStar d σ).val) (σ : Γ) :
    ∀ χ ∈ d.rootDatum.root '' d.base.support,
      characterLattice.galoisRepresentation F Ω d.torus σ χ ∈
        d.rootDatum.root '' d.base.support := by
  rintro _ ⟨k, hk, rfl⟩
  have hmem : ∀ i, i ∈ d.base.support ↔ (d.galoisAction σ).indexEquiv i ∈ d.base.support := by
    rw [hgal]
    exact (pinningStar d σ).property
  refine ⟨(d.galoisAction σ).indexEquiv k, (hmem k).mp hk, ?_⟩
  exact (RootPairing.Hom.root_weightMap_apply _ _ k (d.galoisAction σ).toHom).symm

/-- The geometric centralizer of the torus of Galois pinning data, embedded in the ambient
group, carries adjoint coordinates indexed by the Galois orbits of simple roots. -/
theorem nonempty_adjointCoordinates {D : DiagramReference F} {eps : D.H.affinePoints A}
    {E : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom E.X.hom]
    [LocallyOfFiniteType E.X.hom] (j : E ⟶ D.H) (d : GaloisPinningData F Ω E)
    (hgal : ∀ σ, d.galoisAction σ = (pinningStar d σ).val)
    (hmax : IsMaximalTorus (d.inclusion ≫ j))
    (hmem : eps ∈ (affinePointsTarget d.torus.toGrp (d.inclusion ≫ j) A).range)
    (y : D.H.affinePoints A)
    (hy : y ∈ (D.H.affinePointMap (CommAlgCat.ofHom (inertiaFixedField F).val)).range)
    (halign : (affinePointsTarget d.torus.toGrp (d.inclusion ≫ j) A).range.map
        (MulAut.conj y).toMonoidHom = (affinePointsTarget D.U.toGrp D.u A).range) :
    Nonempty ((⟨d.torus, d.inclusion ≫ j, hmax, hmem, y, hy, halign⟩ :
      TorsionPosition D eps).AdjointCoordinates (E.affinePointsTarget j A).range) := by
  classical
  let s := d.inclusion ≫ j
  let ψ := affinePointsTarget d.torus.toGrp s A
  have : Mono s.hom.hom := hmax.2.1.mono_overHom
  have hψ : Function.Injective ψ := fun x x' h => (cancel_mono s.hom.hom).mp h
  have hψσ : ∀ (σ : Γ) b, ψ (σ • b) = σ • ψ b := by
    intro σ b
    change ((algSpec _).map _ ≫ b) ≫ s.hom.hom = (algSpec _).map _ ≫ (b ≫ s.hom.hom)
    exact Category.assoc _ _ _
  have haxis : Subgroup.centralizer (ψ.range : Set _) ≤ ψ.range := fun a ha =>
    mem_range_of_forall_commute D.redH s hmax a fun b =>
      (Subgroup.mem_centralizer_iff.mp ha _ ⟨b, rfl⟩).symm
  have hcomm : ∀ b, ψ b ∈ Subgroup.centralizer (ψ.range : Set _) := by
    intro b
    rw [Subgroup.mem_centralizer_iff]
    rintro _ ⟨b', rfl⟩
    rw [← map_mul, ← map_mul, mul_comm]
  let R := d.rootDatum.root '' d.base.support
  have hRfin : R.Finite := Set.toFinite _
  have hindep : LinearIndepOn ℤ id R := d.base.linearIndepOn_root.id_image
  have hmt : IsMultiplicativeType d.torus.toGrp := hmax.1.isMultiplicativeType
  obtain ⟨I, hIfin, L, hdeg, c, hc_act, hc_onto, hc_ker⟩ :=
    exists_orbitCoordinates d.torus d.isSplitTorus hmt R hRfin
      (galois_mem_simpleRoots d hgal) hindep
  let toT : Subgroup.centralizer (ψ.range : Set _) →* GroupScheme.affinePoints d.torus.toGrp A :=
    (MonoidHom.ofInjective hψ).symm.toMonoidHom.comp (Subgroup.inclusion haxis)
  have hToT : ∀ a, ψ (toT a) = a.1 := fun a => MonoidHom.apply_ofInjective_symm hψ _
  have hToT' : ∀ b, toT ⟨ψ b, hcomm b⟩ = b := fun b => hψ (hToT _)
  exact ⟨{
    I := I
    finite := hIfin
    L := L
    degree := hdeg
    coord := fun i => (c i).comp toT
    action := by
      intro i σ a
      have h : ∀ h', toT ⟨σ • a.1, h'⟩ = σ • toT a := fun h' =>
        hψ (by rw [hToT, hψσ, hToT])
      change c i (toT _) = σ • c i (toT a)
      rw [h, hc_act]
    onto := by
      intro u
      obtain ⟨b, hb⟩ := hc_onto u
      refine ⟨⟨ψ b, hcomm b⟩, ?_⟩
      change (fun i => c i (toT ⟨ψ b, hcomm b⟩)) = u
      rw [hToT']
      exact hb
    kernel := by
      intro a ha
      have hv := (hc_ker (toT a)).mp ha
      rw [Subgroup.mem_centralizer_iff]
      rintro _ ⟨g, rfl⟩
      have h := (commute_of_simpleRoots d (toT a) (fun k hk => hv _ ⟨k, hk, rfl⟩) g).map
        (affinePointsTarget E j A)
      have ha' : affinePointsTarget E j A
          (affinePointsTarget d.torus.toGrp d.inclusion A (toT a)) = a.1 := by
        rw [← hToT a]
        simp only [ψ, s, affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
      rw [ha'] at h
      exact h.eq.symm }⟩

end TorsionCoordinatesProof

open TorsionCoordinatesProof in
/-- A quasi-split connected centralizer of a torsion point with a reductive integral model has
an unramified torus position with adjoint coordinates on its axis. -/
theorem torsionCoordinates : TorsionCoordinatesStatement := by
  intro F _ _ _ _ _ D A eps α E j htors hα hj _ M hM
  obtain ⟨hE, T, t, TN, hmaxT, hTN, ⟨hom⟩, hmaxj, heps⟩ :=
    exists_torus D.redH eps α E j htors hα hj M hM
  have : IsAffineHom E.X.hom := hE.isAffineHom
  have : Smooth E.X.hom := hE.smooth
  have : LocallyOfFiniteType E.X.hom := inferInstance
  obtain ⟨-, hTsplit, hch⟩ := diagramIntegralChamber M hM T t TN hmaxT hTN ⟨hom⟩
  obtain ⟨-, -, -, -, -, -, -, d, e, rfl, hgal, -⟩ := hch 0
  let eI := torusGroupIso e
  have hmax : IsMaximalTorus (d.inclusion ≫ j) :=
    (IsMaximalTorus.iso_comp_iff eI _).mp (by rw [← Category.assoc]; exact hmaxj)
  have hmem : eps ∈ (affinePointsTarget d.torus.toGrp (d.inclusion ≫ j) A).range := by
    obtain ⟨b, rfl⟩ := heps
    refine ⟨affinePointsTarget T.toGrp (CommGroupScheme.groupHom e.hom) A b, ?_⟩
    simp only [affinePointsTarget_apply, Grp.comp_hom_hom, Category.assoc]
  have hS := IsSplitTorus.of_iso
    ((GroupScheme.baseChange (algebraBaseMap F (inertiaFixedField F))).mapIso eI).symm hTsplit
  obtain ⟨y, hy, halign⟩ := exists_conjugator D.redH (d.inclusion ≫ j) D.u hmax D.maxU hS
    (split_unramified D.W D.modelU.1)
  exact ⟨⟨d.torus, d.inclusion ≫ j, hmax, hmem, y, hy, halign⟩,
    nonempty_adjointCoordinates j d hgal hmax hmem y hy halign⟩

end Langlands.Endoscopy.Weighted.Unramified
