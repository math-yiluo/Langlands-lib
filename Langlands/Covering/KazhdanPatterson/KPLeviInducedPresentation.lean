import Langlands.Covering.KazhdanPatterson.KPLeviGenuineEvaluation
import Langlands.Representation.Induction.ClosedSemidirectFixedVectors

/-! # A parabolic presentation for normalized induction -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option maxRecDepth 5000

namespace Langlands.KazhdanPatterson
open ClosedSemidirect

variable {G H : Type} [Group G] [TopologicalSpace G] [Group H] {k : ℕ}
  {B : Fin k → Type} [∀ i, Group (B i)]

/-- Two power maps and subgroups of the corresponding centralizers. The first
map takes values in the Levi of the parabolic, the other in the product of blocks. -/
structure KPLeviDiagram (T : Triple G) (H : Type) [Group H] (B : Fin k → Type)
    [∀ i, Group (B i)] where
  α : H →* T.M
  β : H →* ∀ i, B i
  U : Subgroup T.M
  S : Subgroup (∀ i, B i)
  left : ∀ u : U, ∀ h, Commute u.val (α h)
  right : ∀ s : S, ∀ h, Commute s.val (β h)

namespace KPLeviDiagram

variable {T : Triple G} (D : KPLeviDiagram T H B)

/-- The pairs of parabolic and block elements having a common power component. -/
def pairs : Subgroup (T.P × (∀ i, B i)) where
  carrier := {x | ∃ (h : H) (u : D.U) (s : D.S),
    T.projection x.1 = D.α h * u.val ∧ x.2 = D.β h * s.val}
  one_mem' := ⟨1,1,1,by simp,by simp⟩
  mul_mem' := by
    rintro x y ⟨h,u,s,hx,hx'⟩ ⟨l,v,t,hy,hy'⟩
    refine ⟨h*l,u*v,s*t,?_,?_⟩
    · rw [Prod.fst_mul,map_mul,hx,hy,map_mul,Subgroup.coe_mul,mul_assoc,
        ← mul_assoc u.val,(D.left u l).eq,mul_assoc,mul_assoc]
    · rw [Prod.snd_mul,hx',hy',map_mul,Subgroup.coe_mul,mul_assoc,
        ← mul_assoc s.val,(D.right s l).eq,mul_assoc,mul_assoc]
  inv_mem' := by
    rintro x ⟨h,u,s,hx,hx'⟩
    refine ⟨h⁻¹,u⁻¹,s⁻¹,?_,?_⟩
    · rw [Prod.fst_inv,map_inv,hx,← (D.left u h).eq,mul_inv_rev,map_inv,Subgroup.coe_inv]
    · rw [Prod.snd_inv,hx',← (D.right s h).eq,mul_inv_rev,map_inv,Subgroup.coe_inv]

/-- Forget the block elements. -/
def parabolic : D.pairs →* T.P := (MonoidHom.fst _ _).comp D.pairs.subtype

/-- The inducing projection. -/
def levi : D.pairs →* T.M := T.projection.comp D.parabolic

variable [LocallyCompactSpace G] [NonarchimedeanGroup G]

/-- The common power pairs with the normalized induction weight. -/
def presentation : KPLeviPresentation G B D.pairs where
  j := T.P.subtype.comp D.parabolic
  b i := (Pi.evalMonoidHom B i).comp ((MonoidHom.snd _ _).comp D.pairs.subtype)
  w := T.halfModulus.comp D.levi

theorem factorization : D.presentation.ScalarFactorization D.levi D.α D.β D.U D.S :=
  fun p => p.property

/-- Lift any parabolic element with the indicated Levi projection. -/
theorem lift (p : T.P) (h : H) (u : D.U) (s : D.S) (hp : T.projection p = D.α h * u.val) :
    ∃ x : D.pairs, D.presentation.j x = p.val ∧ D.presentation.w x = T.halfModulus (T.projection p) ∧
      ∀ i, D.presentation.b i x = (D.β h * s.val) i :=
  ⟨⟨(p,D.β h * s.val),h,u,s,hp,rfl⟩,rfl,rfl,fun _ => rfl⟩

/-- Lift a common power element with no additional scalar factors. -/
theorem power (h : H) : ∃ x : D.pairs, D.presentation.j x = (D.α h).val ∧
    D.presentation.w x = T.halfModulus (D.α h) ∧ ∀ i, D.presentation.b i x = D.β h i := by
  simpa only [T.projection_sectionM, Subgroup.coe_one, mul_one] using!
    D.lift (T.sectionM (D.α h)) h 1 1 (by rw [T.projection_sectionM,Subgroup.coe_one,mul_one])

variable (A : SmoothRep.{0,0,0} ℂ T.M)
  {V : Type} [AddCommGroup V] [Module ℂ V] {ξ : Representation ℂ G V}
local notation "θ" => trivialRadicalCharacter T
set_option quotPrecheck false in
local notation "I" => (trivialRadicalCharacter T).normalizedInductionFunctor.obj A

/-- Evaluation at the identity of an induced function. -/
def eval : I →ₗ[ℂ] A where
  toFun f := (θ).eval T.halfModulus A.representation f 1
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem eval_covariant (p : T.P) (f : I) : eval A ((I).representation p.val f) =
    (T.halfModulus (T.projection p) : ℂ) • A.representation (T.projection p) (eval A f) := by
  change (θ).eval T.halfModulus A.representation ((I).representation p.val f) 1 = _
  rw [(θ).normalizedInductionFunctor_obj_apply,one_mul]
  simpa only [mul_one, show ((θ).inflation p : ℂ) = 1 from rfl,one_mul] using!
    (θ).normalizedInductionFunctor_covariant_P A f p 1

/-- Evaluation of a nonzero spherical function is nonzero under Iwasawa decomposition. -/
theorem eval_ne_zero (K : OpenSubgroup G)
    (hPK : ∀ g : G, ∃ p : T.P, ∃ k : K, g = (p : G) * k)
    (f : I) (hf : f ≠ 0) (hfix : f ∈ fixedVectors (I).representation K.toSubgroup) :
    eval A f ≠ 0 := by
  intro hz
  apply hf
  apply Subtype.ext
  apply Subtype.ext
  funext g
  obtain ⟨p,k,rfl⟩ := hPK g
  have h : (I).representation k.val f = f := hfix k
  have he : (θ).eval T.halfModulus A.representation f (p.val * k.val) =
      (θ).eval T.halfModulus A.representation f p.val := by
    rw [← (θ).normalizedInductionFunctor_obj_apply,h]
  have hp := eval_covariant A p f
  rw [hz,map_zero,smul_zero] at hp
  change (θ).eval T.halfModulus A.representation ((I).representation p.val f) 1 = 0 at hp
  rw [(θ).normalizedInductionFunctor_obj_apply,one_mul] at hp
  exact he.trans hp

include D in
/-- A map into normalized induction that does not vanish on a given spherical
vector supplies a nonzero weighted inducing evaluation at that vector. -/
theorem exists_evaluation (K : OpenSubgroup G) (hK : IsCompact (K : Set G))
    (hPK : ∀ g : G, ∃ p : T.P, ∃ k : K, g = (p : G) * k)
    (j : ξ.IntertwiningMap (I).representation) (x : V) (hx : j x ≠ 0)
    (hxK : x ∈ fixedVectors ξ K.toSubgroup) :
    ∃ E : V →ₗ[ℂ] A, (∀ p v, E (ξ (D.presentation.j p) v) =
      (D.presentation.w p : ℂ) • A.representation (D.levi p) (E v)) ∧
      E x ≠ 0 ∧ E x ∈ fixedVectors A.representation (leviInter K) := by
  have hj : j x ∈ fixedVectors (I).representation K.toSubgroup := by
    intro k
    change (I).representation k.val (j x) = j x
    rw [← j.isIntertwining,show ξ k.val x = x from hxK k]
  refine ⟨(eval A).comp j.toLinearMap,?_,eval_ne_zero A K hPK _ hx hj,
    eval_one_mem_fixedVectors (θ) K hK A ⟨j x,hj⟩⟩
  intro p v
  change eval A (j (ξ (D.presentation.j p) v)) = _
  rw [j.isIntertwining]
  exact eval_covariant A (D.parabolic p) (j v)

end KPLeviDiagram
end Langlands.KazhdanPatterson
