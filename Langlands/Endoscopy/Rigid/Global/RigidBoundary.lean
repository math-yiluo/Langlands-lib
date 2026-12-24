import Langlands.Endoscopy.Rigid.Global.CentralBoundary
import Langlands.Endoscopy.Rigid.Global.QuotientH1
import Langlands.Endoscopy.Rigid.Global.Transgression

/-! # Central boundary and rigid lifting

The middle and right squares after (3.18) in Kaletha, *Global rigid
inner forms*, with the exact image of the map to pairs of classes and
band homomorphisms. No commutativity of the middle group is needed for
the lifting criterion.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global.CentralQuotient

open Galois TwistedConjugacy StableOrbit

universe u v w t

variable {F : Type u} [Field F] [NumberField F] {ι : PlaceEmbeddings F (AlgebraicClosure F)}
  {A : Type v} [CommGroup A] [MulDistribMulAction Gal(AlgebraicClosure F/F) A]
  {Q : Type t} [Group Q] [MulDistribMulAction Gal(AlgebraicClosure F/F) Q]

local notation "Γ" => Gal(AlgebraicClosure F/F)

section

variable {G : Type w} [Group G] [MulDistribMulAction Gal(AlgebraicClosure F/F) G]
  (D : CentralQuotient Gal(AlgebraicClosure F/F) A G Q) (E : PExtension ι)

private theorem exists_centralHom (φ : InvariantHom ι D.incl.range) :
    ∃ f : InvariantHom ι (⊤ : Subgroup A), ∀ p, D.incl (f.val p) = φ.val p := by
  obtain ⟨k, hk, he⟩ := D.liftKer φ.val φ.property.1 (fun p => D.kills _ (φ.property.2.1 p))
  let f : P ι (AlgebraicClosure F) →* A := {
    toFun := k
    map_one' := by apply D.injective; rw [he, map_one, map_one]
    map_mul' := fun p r => by apply D.injective; rw [he, map_mul, map_mul, he, he] }
  refine ⟨⟨f, hk, fun _ => Subgroup.mem_top _, fun σ p => ?_⟩, he⟩
  apply D.injective
  change D.incl (k (σ • p)) = D.incl (σ • k p)
  rw [he, D.incl_smul, he, φ.property.2.2]

/-- Express a band map with image in the central subgroup in its own coefficients. -/
def centralHom (φ : InvariantHom ι D.incl.range) : InvariantHom ι (⊤ : Subgroup A) :=
  (D.exists_centralHom φ).choose

theorem incl_centralHom (φ : InvariantHom ι D.incl.range) (p : P ι (AlgebraicClosure F)) :
    D.incl ((D.centralHom φ).val p) = φ.val p := (D.exists_centralHom φ).choose_spec p

/-- Changing between the abstract kernel and its image in the middle group. -/
def centralEquiv : InvariantHom ι D.incl.range ≃ InvariantHom ι (⊤ : Subgroup A) where
  toFun := D.centralHom
  invFun f := ⟨D.incl.comp f.val, f.property.1.comp D.incl, fun p => ⟨f.val p, rfl⟩,
    fun σ p => (congrArg D.incl (f.property.2.2 σ p)).trans (D.incl_smul σ (f.val p))⟩
  left_inv φ := Subtype.ext (MonoidHom.ext (D.incl_centralHom φ))
  right_inv _ := Subtype.ext (MonoidHom.ext fun p => D.injective (D.incl_centralHom _ p))

/-- Evaluate the extension class in the central kernel before mapping to the middle group. -/
def theta (φ : InvariantHom ι D.incl.range) : DiscreteH2 Γ A :=
  transgression E (D.centralHom φ)

theorem boundary_toQuotientH1 (x : RigidH1 E G D.incl.range) :
    D.boundary (toQuotientH1 E D.proj D.kills D.proj_smul x) =
      D.theta E (restriction E D.central x) := by
  induction x using Quotient.inductionOn with
  | _ z =>
    let a := GlobalSection.ofExtension E
    rw [theta, transgression_eq E a]
    refine D.boundary_eq (b := z.val.val ∘ a.s)
      ⟨z.property.1.comp_continuous a.continuous, quotientCocycle E D.proj D.kills D.proj_smul z,
        rfl, fun σ => (quotientCocycle_section E D.proj D.kills D.proj_smul a z σ).symm⟩ ?_
    intro σ τ
    change D.incl ((D.centralHom (restriction E D.central (RigidH1.mk E z))).val
      (a.factorSet.val (σ, τ))) * _ = _
    rw [D.incl_centralHom]
    exact (a.isSplitting_eval D.central z).2 σ τ

/-- A quotient class and a band homomorphism come from one rigid class exactly
when their images in the second cohomology of the central subgroup agree. -/
theorem exists_rigid_iff (x : LocallyConstantH1 Γ Q) (φ : InvariantHom ι D.incl.range) :
    (∃ y : RigidH1 E G D.incl.range, toQuotientH1 E D.proj D.kills D.proj_smul y = x ∧
      restriction E D.central y = φ) ↔ D.boundary x = D.theta E φ := by
  constructor
  · rintro ⟨y, rfl, rfl⟩
    exact D.boundary_toQuotientH1 E y
  · intro h
    let a := GlobalSection.ofExtension E
    rw [theta, transgression_eq E a, D.boundary_eq_iff] at h
    obtain ⟨b, ⟨hl, z, hz, he⟩, hc⟩ := h
    have hb : a.IsSplitting φ b := by
      refine ⟨hl, fun σ τ => ?_⟩
      rw [← D.incl_centralHom φ]
      exact hc σ τ
    let t := a.sectionCocycle D.central φ b hb
    refine ⟨RigidH1.mk E t, Subtype.ext ?_, a.restriction_sectionCocycle D.central φ b hb⟩
    rw [toQuotientH1_mk, ← hz]
    apply congrArg (Quotient.mk (cohomologySetoid Γ Q))
    apply Subtype.ext
    funext σ
    have ht : t.val.val (a.s σ) = b σ := congrFun (a.eval_sectionCocycle D.central φ b hb) σ
    rw [quotientCocycle_section E _ _ _ a, ht, he]

theorem mem_range_toQuotientH1_iff (x : LocallyConstantH1 Γ Q) :
    x ∈ Set.range (toQuotientH1 E D.proj D.kills D.proj_smul) ↔
      D.boundary x ∈ Set.range (D.theta E) := by
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨_, (D.boundary_toQuotientH1 E y).symm⟩
  · rintro ⟨φ, h⟩
    obtain ⟨y, hy, _⟩ := (D.exists_rigid_iff E x φ).mpr h.symm
    exact ⟨y, hy⟩

theorem toQuotientH1_surjective
    (h : Function.Surjective (transgression (Z := (⊤ : Subgroup A)) E)) :
    Function.Surjective (toQuotientH1 E D.proj D.kills D.proj_smul) := by
  intro x
  obtain ⟨f, hf⟩ := h (D.boundary x)
  apply (D.mem_range_toQuotientH1_iff E x).mpr
  refine ⟨D.centralEquiv.symm f, ?_⟩
  change transgression E (D.centralEquiv (D.centralEquiv.symm f)) = _
  rw [Equiv.apply_symm_apply, hf]

end

/-- The right square with abelian middle group. -/
theorem map_theta {G : Type w} [CommGroup G] [MulDistribMulAction Γ G]
    (D : CentralQuotient Γ A G Q) (E : PExtension ι) (φ : InvariantHom ι D.incl.range) :
    DiscreteH2.map (ContinuousMonoidHom.id Γ) D.incl D.incl_smul (D.theta E φ) =
      transgression E φ := by
  let a := GlobalSection.ofExtension E
  rw [theta, transgression_eq E a, transgression_eq E a]
  exact congrArg DiscreteH2.mk (show DiscreteH2.mapCocycles (ContinuousMonoidHom.id Γ)
    D.incl D.incl_smul (a.factorSet.push (D.centralHom φ).val (D.centralHom φ).property.1
      (D.centralHom φ).property.2.2) = a.factorSet.push φ.val φ.property.1 φ.property.2.2 from
    Subtype.ext (funext fun p => D.incl_centralHom φ (a.factorSet.val p)))

end Langlands.Endoscopy.Rigid.Global.CentralQuotient
