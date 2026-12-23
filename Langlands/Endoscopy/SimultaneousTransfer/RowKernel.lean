import Langlands.Endoscopy.SimultaneousTransfer.RowCohomology
import Langlands.Endoscopy.LocalDuality.TorusRestrictionTheorem
import Langlands.GroupScheme.Rational.LocalToricComponentH1
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed
import Mathlib.GroupTheory.FiniteAbelian.Duality

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.RegularModel

open Langlands.GroupScheme GaloisPointComparison LocalDuality

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {F : Type u} [Field F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} {p : rationalPoints G} (m : RegularModel α p)

local notation "K" => AlgebraicClosure F

/-- The commutative group scheme of the full twisted centralizer. -/
def full : CommGroupScheme (Spec (CommRingCat.of F)) := { m.Z with comm := m.commutative }

/-- The centralizer map factors over the ground field through a torus. -/
def ThroughTorus : Prop :=
  ∃ (T : CommGroupScheme (Spec (CommRingCat.of F))), IsTorus T.toGrp ∧
    ∃ (j : m.full ⟶ T) (i : T.toGrp ⟶ G), CommGroupScheme.groupHom j ≫ i = m.i

omit [CharZero F] in
theorem throughTorus_of_torus (h : IsTorus m.Z) : m.ThroughTorus :=
  ⟨m.full, h, 𝟙 _, m.i, Category.id_comp _⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- Finiteness for the full commutative group, including its component group. -/
theorem finite_full : Finite (TorusH1 F K m.full) := by
  obtain ⟨n, r, hr, cover⟩ := localToricComponentH1Finiteness F K m.Z m.commutative m.torus
  let C := baseChangeCoeffEquiv F K m.Z
  let z (i : Fin n) : TwistedConjugacy.Cocycle (K ≃ₐ[F] K) (m.Z.affinePoints (CommAlgCat.of F K)) :=
    ⟨fun σ => C (r i σ), fun σ τ => by
      dsimp only [C]
      rw [(hr i).1 σ τ, map_mul, baseChangeCoeffEquiv_rationalConjugate]; rfl⟩
  have hz (i : Fin n) : IsLocallyConstant (z i).val := by
    apply (continuousFiniteRecovery F K m.Z (z i)).1.mpr
    simpa only [z, C, MulEquiv.symm_apply_apply] using hr i
  apply Finite.of_surjective (fun i => lcClass (z i) (hz i))
  rintro ⟨_, c, hc, rfl⟩
  obtain ⟨i, t, ht⟩ := cover _ ((continuousFiniteRecovery F K m.Z c).1.mp hc)
  refine ⟨i, Subtype.ext (Quotient.sound ⟨C t, fun σ => ?_⟩)⟩
  have h := congrArg C (ht σ)
  simp only [C, MulEquiv.apply_symm_apply, map_mul, map_inv,
    baseChangeCoeffEquiv_rationalConjugate] at h
  exact h

variable (hG : IsConnectedReductive G) (ht : m.ThroughTorus)

/-- On the full centralizer, the pointed fiber is cut out by a group homomorphism
into torsion coinvariants of the algebraic fundamental group. -/
theorem exists_obstruction (hG : IsConnectedReductive G) (ht : m.ThroughTorus) :
    ∃ f : TorusH1 F K m.full →* ReductiveClasses F K G hG,
      ∀ x, (schemeH1Map F K m.i x).val = TwistedConjugacy.neutral _ _ ↔ f x = 1 := by
  obtain ⟨T, hT, j, i, hi⟩ := ht
  obtain ⟨d, hd⟩ := (torusDuality F K T hT).1.2.2.1.exists
  let f := (reductiveClassesMap F K hT.isConnectedReductive_of_fieldSplitting hG i).comp
    ((torusToReductive F K T hT).comp (d.toMonoidHom.comp (torusH1Map F K j)))
  have hf (x : TorusH1 F K m.full) :
      HasReductiveInvariant F K G hG (schemeH1Map F K m.i x) (f x) := by
    have h := (reductiveInvariant_holds F K).2 T hT d hd (torusH1Map F K j x)
    have h' := ((reductiveInvariant_holds F K).1 T.toGrp
      hT.isConnectedReductive_of_fieldSplitting).2.2 G hG i _ _ h
    rw [← hi, ← schemeH1Map_comp]
    exact h'
  have h1 := hf 1
  rw [map_one] at h1
  have hn : (schemeH1Map F K m.i (1 : TorusH1 F K m.full)).val = TwistedConjugacy.neutral _ _ :=
    congrArg (Quotient.mk _) (Subtype.ext (funext fun _ =>
      map_one (affinePointsTarget m.Z m.i (CommAlgCat.of F K))))
  obtain ⟨uniq, sep, _⟩ := (reductiveInvariant_holds F K).1 G hG
  refine ⟨f, fun x => ⟨fun hx => ?_, fun hx => ?_⟩⟩
  · have he : schemeH1Map F K m.i x = schemeH1Map F K m.i (1 : TorusH1 F K m.full) :=
      Subtype.ext (hx.trans hn.symm)
    exact (uniq _).unique (hf x) (he.symm ▸ h1)
  · have h := hf x
    rw [hx] at h
    exact (congrArg Subtype.val (sep _ _ _ h h1)).trans hn

/-- The subgroup of full centralizer cohomology that indexes rational classes. -/
def classSubgroup (hG : IsConnectedReductive G) (ht : m.ThroughTorus) :
    Subgroup (TorusH1 F K m.full) :=
  (m.exists_obstruction hG ht).choose.ker

theorem mem_classSubgroup (x : TorusH1 F K m.full) :
    x ∈ m.classSubgroup hG ht ↔
      (schemeH1Map F K m.i x).val = TwistedConjugacy.neutral _ _ :=
  ((m.exists_obstruction hG ht).choose_spec x).symm

/-- The identification with the pointed fiber retains the actual cocycle class. -/
def subgroupEquiv (hG : IsConnectedReductive G) (ht : m.ThroughTorus) :
    m.ClassKernel ≃ ↥(m.classSubgroup hG ht) :=
  Equiv.subtypeEquivRight (fun x => (m.mem_classSubgroup hG ht x).symm)

theorem extend_character (χ : m.classSubgroup hG ht →* ℂˣ) :
    ∃ ψ : TorusH1 F K m.full →* ℂˣ, ∀ x : m.classSubgroup hG ht, ψ x.val = χ x := by
  have := m.finite_full
  have : NeZero (Monoid.exponent (TorusH1 F K m.full)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
  obtain ⟨ψ, hψ⟩ := MonoidHom.domRestrict_surjective ℂ (m.classSubgroup hG ht) χ
  exact ⟨ψ, fun x => DFunLike.congr_fun hψ x⟩

/-- In the torus case the extending character is evaluation at a Galois-fixed
point of the dual torus, normalized by the local Tate pairing. -/
theorem exists_dual (h : IsTorus m.Z) (χ : m.classSubgroup hG ht →* ℂˣ) :
    ∃ κ : fixedDual (torusAction F K m.full), ∀ x : m.classSubgroup hG ht,
      HasTorusValue F K m.full κ x.val (χ x) := by
  obtain ⟨ψ, hψ⟩ := m.extend_character hG ht χ
  obtain ⟨e, he⟩ := (torusDuality F K m.full h).1.2.2.2.exists
  obtain ⟨c, hc⟩ := e.surjective ψ
  obtain ⟨κ, rfl⟩ := QuotientGroup.mk_surjective c
  refine ⟨κ, fun x => (he κ _ _).mp ?_⟩
  rw [← hψ, ← hc]
  rfl

end Langlands.Endoscopy.SimultaneousTransfer.RegularModel
