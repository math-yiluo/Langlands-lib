import Langlands.Group.Mostow.NaturalSemisimple
import Langlands.Group.ClosedOrbit
import Langlands.GroupScheme.Reductive.PolynomialSemisimplicity

/-! # Self-adjoint conjugates of matrix groups without unipotent normal subgroups -/

noncomputable section

open Matrix MvPolynomial
open Langlands.Group.AlgebraicMatrixPowers Langlands.GroupScheme.GeneralLinear
open Langlands.GroupScheme.PolynomialSemisimplicity

set_option autoImplicit false

namespace Langlands.Group.Mostow

variable {ι : Type} [Fintype ι] [DecidableEq ι] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem continuous_values : Continuous (fun g : GL ι ℂ => values g) := by
  refine continuous_pi fun k => ?_
  cases k with
  | entry i j => exact Units.continuous_val.matrix_elem i j
  | inverseEntry i j => exact Units.continuous_coe_inv.matrix_elem i j

/-- A homomorphism of matrix groups whose matrix entries are polynomials in the entries and the
inverse entries. -/
def HasPolynomialEntries (ψ : GL ι ℂ →* GL κ ℂ) : Prop :=
  ∃ P : κ → κ → MvPolynomial (Coordinate ι) ℂ, ∀ h a b,
    (ψ h : Matrix κ κ ℂ) a b = eval (values h) (P a b)

theorem HasPolynomialEntries.continuous {ψ : GL ι ℂ →* GL κ ℂ} (hψ : HasPolynomialEntries ψ) :
    Continuous fun h => (ψ h : Matrix κ κ ℂ) := by
  obtain ⟨P, hP⟩ := hψ
  refine continuous_matrix fun a b => ?_
  simp_rw [hP]
  exact (MvPolynomial.continuous_eval _).comp continuous_values

/-- The graph `h ↦ diag (h, ψ h)` of a homomorphism of matrix groups. -/
def graphHom (ψ : GL ι ℂ →* GL κ ℂ) : GL ι ℂ →* GL (ι ⊕ κ) ℂ :=
  MonoidHom.toHomUnits
    { toFun := fun h => fromBlocks (h : Matrix ι ι ℂ) 0 0 (ψ h : Matrix κ κ ℂ)
      map_one' := by rw [map_one, Units.val_one, Units.val_one, fromBlocks_one]
      map_mul' := fun a b => by
        rw [map_mul, Units.val_mul, Units.val_mul, fromBlocks_multiply]
        simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add] }

theorem coe_graphHom (ψ : GL ι ℂ →* GL κ ℂ) (h : GL ι ℂ) :
    ((graphHom ψ h : GL (ι ⊕ κ) ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) =
      fromBlocks (h : Matrix ι ι ℂ) 0 0 (ψ h : Matrix κ κ ℂ) :=
  rfl

theorem coe_graphHom_inv (ψ : GL ι ℂ →* GL κ ℂ) (h : GL ι ℂ) :
    (((graphHom ψ h)⁻¹ : GL (ι ⊕ κ) ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) =
      fromBlocks ((h⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) 0 0 (((ψ h)⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) := by
  rw [← map_inv, coe_graphHom, map_inv]

variable (κ) in
/-- The coordinates of the upper left block of a matrix indexed by `ι ⊕ κ`. -/
def blockCoord : Coordinate ι → Coordinate (ι ⊕ κ)
  | .entry i j => .entry (Sum.inl i) (Sum.inl j)
  | .inverseEntry i j => .inverseEntry (Sum.inl i) (Sum.inl j)

theorem values_graphHom_comp (ψ : GL ι ℂ →* GL κ ℂ) (h : GL ι ℂ) :
    values (graphHom ψ h) ∘ blockCoord κ = values h := by
  funext c
  cases c with
  | entry i j => rfl
  | inverseEntry i j =>
    change (((graphHom ψ h)⁻¹ : GL (ι ⊕ κ) ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Sum.inl i) (Sum.inl j) =
      ((h⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) i j
    rw [coe_graphHom_inv]
    rfl

/-- The graph of a polynomial homomorphism on a polynomially defined subgroup is polynomially
defined. -/
theorem isPolynomiallyDefined_map_graphHom (H : Subgroup (GL ι ℂ))
    (hpoly : IsPolynomiallyDefined H) (ψ : GL ι ℂ →* GL κ ℂ) (hψ : HasPolynomialEntries ψ) :
    IsPolynomiallyDefined (H.map (graphHom ψ)) := by
  obtain ⟨S, hS⟩ := hpoly
  obtain ⟨P, hP⟩ := hψ
  refine ⟨(Set.range fun p : ι × κ => X (Coordinate.entry (Sum.inl p.1) (Sum.inr p.2))) ∪
    (Set.range fun p : κ × ι => X (Coordinate.entry (Sum.inr p.1) (Sum.inl p.2))) ∪
    (Set.range fun p : κ × κ => X (Coordinate.entry (Sum.inr p.1) (Sum.inr p.2)) -
      rename (blockCoord κ) (P p.1 p.2)) ∪
    rename (blockCoord κ) '' S, fun g => ⟨?_, fun hg => ?_⟩⟩
  · rintro ⟨h, hh, rfl⟩ p hp
    have hv := values_graphHom_comp ψ h
    rcases hp with (((⟨⟨i, a⟩, rfl⟩ | ⟨⟨a, i⟩, rfl⟩) | ⟨⟨a, b⟩, rfl⟩) | ⟨q, hq, rfl⟩)
    · rw [eval_X]
      rfl
    · rw [eval_X]
      rfl
    · rw [map_sub, eval_X, eval_rename, hv, ← hP h a b, sub_eq_zero]
      rfl
    · rw [eval_rename, hv]
      exact (hS h).mp hh q hq
  · have e12 : ∀ i a, (g : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Sum.inl i) (Sum.inr a) = 0 := fun i a => by
      have := hg _ (Or.inl (Or.inl (Or.inl ⟨(i, a), rfl⟩)))
      rw [eval_X] at this
      exact this
    have e21 : ∀ a i, (g : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Sum.inr a) (Sum.inl i) = 0 := fun a i => by
      have := hg _ (Or.inl (Or.inl (Or.inr ⟨(a, i), rfl⟩)))
      rw [eval_X] at this
      exact this
    have e22 : ∀ a b, (g : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Sum.inr a) (Sum.inr b) =
        eval (values g) (rename (blockCoord κ) (P a b)) := fun a b => by
      have := hg _ (Or.inl (Or.inr ⟨(a, b), rfl⟩))
      rw [map_sub, eval_X, sub_eq_zero] at this
      exact this
    have eH : ∀ q ∈ S, eval (values g) (rename (blockCoord κ) q) = 0 := fun q hq =>
      hg _ (Or.inr ⟨q, hq, rfl⟩)
    let A : Matrix ι ι ℂ := Matrix.of fun i j => (g : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Sum.inl i) (Sum.inl j)
    let A' : Matrix ι ι ℂ :=
      Matrix.of fun i j => ((g⁻¹ : GL (ι ⊕ κ) ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) (Sum.inl i) (Sum.inl j)
    have hAA' : A * A' = 1 := by
      ext i j
      have := congrFun (congrFun g.mul_inv (Sum.inl i)) (Sum.inl j)
      simpa [A, A', Matrix.mul_apply, Fintype.sum_sum_type, e12, Matrix.one_apply] using this
    have hA'A : A' * A = 1 := by
      ext i j
      have := congrFun (congrFun g.inv_mul (Sum.inl i)) (Sum.inl j)
      simpa [A, A', Matrix.mul_apply, Fintype.sum_sum_type, e21, Matrix.one_apply] using this
    let h : GL ι ℂ := ⟨A, A', hAA', hA'A⟩
    have hv : values g ∘ blockCoord κ = values h := by
      funext c
      cases c <;> rfl
    have hh : h ∈ H := (hS h).mpr fun q hq => by
      rw [← hv, ← eval_rename]
      exact eH q hq
    refine ⟨h, hh, ?_⟩
    apply Units.ext
    ext x y
    rcases x with i | a <;> rcases y with j | b
    · rfl
    · exact (e12 i b).symm
    · exact (e21 a j).symm
    · change (ψ h : Matrix κ κ ℂ) a b = _
      rw [e22, eval_rename, hv, hP]

theorem continuous_graphHom {ψ : GL ι ℂ →* GL κ ℂ} (hψ : HasPolynomialEntries ψ) :
    Continuous (graphHom ψ) := by
  rw [Units.continuous_iff]
  refine ⟨Continuous.matrix_fromBlocks Units.continuous_val continuous_const continuous_const
    hψ.continuous, ?_⟩
  have : (fun h => (((graphHom ψ h)⁻¹ : GL (ι ⊕ κ) ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ)) =
      fun h => fromBlocks ((h⁻¹ : GL ι ℂ) : Matrix ι ι ℂ) 0 0 ((ψ h⁻¹ : GL κ ℂ) : Matrix κ κ ℂ) := by
    funext h
    rw [← map_inv]
    rfl
  rw [this]
  exact Continuous.matrix_fromBlocks Units.continuous_coe_inv continuous_const continuous_const
    (hψ.continuous.comp continuous_inv)

theorem isConnected_map_graphHom (H : Subgroup (GL ι ℂ)) (hconn : IsConnected (H : Set (GL ι ℂ)))
    {ψ : GL ι ℂ →* GL κ ℂ} (hψ : HasPolynomialEntries ψ) :
    IsConnected ((H.map (graphHom ψ) : Subgroup (GL (ι ⊕ κ) ℂ)) : Set (GL (ι ⊕ κ) ℂ)) := by
  rw [Subgroup.coe_map]
  exact hconn.image _ (continuous_graphHom hψ).continuousOn

theorem fromBlocks_pow (A : Matrix ι ι ℂ) (D : Matrix κ κ ℂ) (m : ℕ) :
    fromBlocks A 0 0 D ^ m = fromBlocks (A ^ m) 0 0 (D ^ m) := by
  induction m with
  | zero => rw [pow_zero, pow_zero, pow_zero, fromBlocks_one]
  | succ m ih =>
    rw [pow_succ, ih, fromBlocks_multiply, pow_succ, pow_succ]
    simp only [Matrix.mul_zero, Matrix.zero_mul, add_zero, zero_add]

/-- The graph of a homomorphism on a group without unipotent normal subgroups has none. -/
theorem unip_map_graphHom (H : Subgroup (GL ι ℂ)) (ψ : GL ι ℂ →* GL κ ℂ)
    (hunip : ∀ N : Subgroup H, N.Normal →
      (∀ g ∈ N, IsNilpotent (((g : GL ι ℂ) : Matrix ι ι ℂ) - 1)) → N = ⊥) :
    ∀ N : Subgroup (H.map (graphHom ψ)), N.Normal →
      (∀ g ∈ N, IsNilpotent (((g : GL (ι ⊕ κ) ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) - 1)) → N = ⊥ := by
  intro N hN hNu
  let π : H →* H.map (graphHom ψ) := (graphHom ψ).subgroupMap H
  have hπ : Function.Surjective π := (graphHom ψ).subgroupMap_surjective H
  have hcomap : N.comap π = ⊥ := by
    apply hunip _ (hN.comap π)
    intro g hg
    obtain ⟨m, hm⟩ := hNu _ hg
    refine ⟨m, ?_⟩
    have hblock : ((((π g : H.map (graphHom ψ)) : GL (ι ⊕ κ) ℂ) : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) - 1) =
        fromBlocks (((g : GL ι ℂ) : Matrix ι ι ℂ) - 1) 0 0 ((ψ g : Matrix κ κ ℂ) - 1) := by
      change fromBlocks _ 0 0 _ - 1 = _
      ext x y
      rcases x with i | a <;> rcases y with j | b <;> simp [Matrix.one_apply]
    rw [hblock, fromBlocks_pow] at hm
    funext i j
    exact congrFun (congrFun hm (Sum.inl i)) (Sum.inl j)
  rw [eq_bot_iff]
  intro x hx
  obtain ⟨g, rfl⟩ := hπ x
  have hg : g ∈ N.comap π := hx
  rw [hcomap, Subgroup.mem_bot] at hg
  rw [hg, map_one]
  exact Subgroup.one_mem _

/-- Semisimplicity is inherited along a surjective homomorphism of the acting groups. -/
theorem isSemisimpleRepresentation_comp {G G' V : Type*} [Group G] [Group G']
    [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (π : G' →* G)
    (hπ : Function.Surjective π) (h : ρ.IsSemisimpleRepresentation) :
    Representation.IsSemisimpleRepresentation (ρ.comp π) := by
  let e : Subrepresentation ρ ≃o Subrepresentation (ρ.comp π) :=
    { toFun := fun N => ⟨N.toSubmodule, fun g _ hv => N.apply_mem_toSubmodule (π g) hv⟩
      invFun := fun N => ⟨N.toSubmodule, fun g v hv => by
        obtain ⟨g', rfl⟩ := hπ g
        exact N.apply_mem_toSubmodule g' hv⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_rel_iff' := Iff.rfl }
  exact e.complementedLattice_iff.1 h

/-- The defining representation of the graph group, pulled back to `H`, is semisimple. -/
theorem isSemisimpleRepresentation_graph (H : Subgroup (GL ι ℂ))
    (hpoly : IsPolynomiallyDefined H) (hconn : IsConnected (H : Set (GL ι ℂ)))
    (hunip : ∀ N : Subgroup H, N.Normal →
      (∀ g ∈ N, IsNilpotent (((g : GL ι ℂ) : Matrix ι ι ℂ) - 1)) → N = ⊥)
    (ψ : GL ι ℂ →* GL κ ℂ) (hψ : HasPolynomialEntries ψ) :
    Representation.IsSemisimpleRepresentation
      ((natRep (H.map (graphHom ψ))).comp ((graphHom ψ).subgroupMap H)) :=
  isSemisimpleRepresentation_comp _ _ ((graphHom ψ).subgroupMap_surjective H)
    (isSemisimpleRepresentation_natRep (H.map (graphHom ψ))
      (isPolynomiallyDefined_map_graphHom H hpoly ψ hψ) (isConnected_map_graphHom H hconn hψ)
      (unip_map_graphHom H ψ hunip))

/-- Kronecker powers of right translation have polynomial entries. -/
theorem hasPolynomialEntries_word (D : ℕ) :
    HasPolynomialEntries ((wordHom ℂ ((ι × ι) ⊕ (ι × ι)) D).comp (rightHom ℂ ι)) := by
  let W := wordHom (CoordinateRing ι ℂ) ((ι × ι) ⊕ (ι × ι)) D
    (rightHom (CoordinateRing ι ℂ) ι (universal ι ℂ))
  choose P hP using fun a b => Ideal.Quotient.mk_surjective (W a b)
  refine ⟨P, fun h a b => ?_⟩
  have hh : h = Matrix.GeneralLinearGroup.map (classify (R := ℂ) h).toRingHom (universal ι ℂ) :=
    (point_classify (R := ℂ) h).symm
  have hW : (wordHom ℂ ((ι × ι) ⊕ (ι × ι)) D).comp (rightHom ℂ ι) h =
      Matrix.GeneralLinearGroup.map (classify (R := ℂ) h).toRingHom W := by
    rw [MonoidHom.comp_apply, hh, rightHom_map, wordHom_map, ← hh]
  rw [hW]
  change (classify (R := ℂ) h) (W a b) = _
  rw [← hP a b, ← Ideal.Quotient.mkₐ_eq_mk ℂ, classify_quotient]
  rfl

/-- **Complete reducibility of polynomial functions.** For a connected polynomially defined
subgroup `H` of `GL_ι(ℂ)` without nontrivial normal subgroups of unipotent matrices, right
translation by `H` on polynomial functions of pairs of matrices is semisimple. -/
theorem isSemisimpleRepresentation_subgroupRep (H : Subgroup (GL ι ℂ))
    (hpoly : IsPolynomiallyDefined H) (hconn : IsConnected (H : Set (GL ι ℂ)))
    (hunip : ∀ N : Subgroup H, N.Normal →
      (∀ g ∈ N, IsNilpotent (((g : GL ι ℂ) : Matrix ι ι ℂ) - 1)) → N = ⊥) :
    Representation.IsSemisimpleRepresentation (ClosedOrbit.subgroupRep H) := by
  let K := (ι × ι) ⊕ (ι × ι)
  let ψ : ∀ D : ℕ, GL ι ℂ →* GL (Fin D → K ⊕ Unit) ℂ := fun D =>
    (wordHom ℂ K D).comp (rightHom ℂ ι)
  let φ : ∀ D : ℕ, ((ι ⊕ (Fin D → K ⊕ Unit)) → ℂ) →ₗ[ℂ] MvPolynomial K ℂ := fun D =>
    (wordMap ℂ K D).comp
      ({ toFun := fun u => u ∘ Sum.inr
         map_add' := fun _ _ => rfl
         map_smul' := fun _ _ => rfl } :
        ((ι ⊕ (Fin D → K ⊕ Unit)) → ℂ) →ₗ[ℂ] ((Fin D → K ⊕ Unit) → ℂ))
  have key : Representation.IsSemisimpleRepresentation
      ((polyRep (rightHom ℂ ι)).comp H.subtype) := by
    refine isSemisimpleRepresentation_of_cover ((polyRep (rightHom ℂ ι)).comp H.subtype)
      (U := fun D : ℕ => (ι ⊕ (Fin D → K ⊕ Unit)) → ℂ)
      (fun D => (natRep (H.map (graphHom (ψ D)))).comp ((graphHom (ψ D)).subgroupMap H))
      (fun D => isSemisimpleRepresentation_graph H hpoly hconn hunip (ψ D)
        (hasPolynomialEntries_word D))
      φ (fun D g u => ?_) (fun p => ⟨p.totalDegree, ?_⟩)
    · have hrestr : (fun a => (((graphHom (ψ D) (g : GL ι ℂ) : GL (ι ⊕ (Fin D → K ⊕ Unit)) ℂ) :
          Matrix (ι ⊕ (Fin D → K ⊕ Unit)) (ι ⊕ (Fin D → K ⊕ Unit)) ℂ) *ᵥ u) (Sum.inr a)) =
          ((ψ D g : GL (Fin D → K ⊕ Unit) ℂ) : Matrix (Fin D → K ⊕ Unit) (Fin D → K ⊕ Unit) ℂ) *ᵥ
            (u ∘ Sum.inr) := by
        funext a
        simp [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, coe_graphHom]
      change wordMap ℂ K D (fun a => (((graphHom (ψ D) (g : GL ι ℂ) :
          GL (ι ⊕ (Fin D → K ⊕ Unit)) ℂ) :
          Matrix (ι ⊕ (Fin D → K ⊕ Unit)) (ι ⊕ (Fin D → K ⊕ Unit)) ℂ) *ᵥ u) (Sum.inr a)) =
        polyRep (rightHom ℂ ι) (g : GL ι ℂ) (wordMap ℂ K D (u ∘ Sum.inr))
      rw [hrestr, polyRep_apply]
      rw [show ((ψ D g : GL (Fin D → K ⊕ Unit) ℂ) :
          Matrix (Fin D → K ⊕ Unit) (Fin D → K ⊕ Unit) ℂ) =
        kroneckerPower D (padded ((rightHom ℂ ι (g : GL ι ℂ) : GL K ℂ) : Matrix K K ℂ)) from rfl]
      exact wordMap_mulVec D _ (u ∘ Sum.inr)
    · obtain ⟨c, hc⟩ := exists_wordMap_eq (k := ℂ) (κ := K) (le_refl p.totalDegree)
      exact ⟨Sum.elim 0 c, hc⟩
  exact key

/-- **Mostow's theorem on self-adjoint conjugates.** A connected subgroup `H` of `GL_ι(ℂ)` cut out
by polynomial equations in the entries and inverse entries, with no nontrivial normal subgroup
of unipotent matrices, has a conjugate `x H x⁻¹` stable under conjugate transpose. -/
theorem exists_conj_star_mem (H : Subgroup (GL ι ℂ)) (hpoly : IsPolynomiallyDefined H)
    (hconn : IsConnected (H : Set (GL ι ℂ)))
    (hunip : ∀ N : Subgroup H, N.Normal →
      (∀ g ∈ N, IsNilpotent (((g : GL ι ℂ) : Matrix ι ι ℂ) - 1)) → N = ⊥) :
    ∃ x : GL ι ℂ, ∀ g : GL ι ℂ, x⁻¹ * g * x ∈ H → x⁻¹ * star g * x ∈ H := by
  have := isSemisimpleRepresentation_subgroupRep H hpoly hconn hunip
  exact ClosedOrbit.exists_conj_star_mem H hpoly

end Langlands.Group.Mostow
