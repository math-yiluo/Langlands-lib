import Langlands.Endoscopy.Weighted.ContinuousLogPairing

/-! # The logarithm cup for the intermediate torus complex -/
noncomputable section
namespace Langlands.Endoscopy.Weighted.TorusEnlargement
open Principal WeylCup TorusLogCup TorusLogarithm
set_option maxHeartbeats 1800000
set_option maxRecDepth 5000

variable {Γ W M : Type} [Group Γ] [Group W] [CommGroup M] [MulDistribMulAction W M]
  {π : W →* Γ} {U V R S A B J K : Type*} [CommGroup U] [CommGroup V] [CommGroup R]
  [CommGroup S] [CommGroup A] [CommGroup B] [CommGroup J] [CommGroup K]
  {C : TorusComplex Γ U V} {D : TorusComplex W R S}
  {E : TorusEnlargement C A} {H : TorusEnlargement D B}
  {L : TorusComplex W J K} {p : L.Map (restrict (MonoidHom.id W) H.full)}
  (T : TorusLogCup (restrict π E.full) p M)

/-- Forget the auxiliary point on the dual side while retaining the
logarithm space. This enlarges the kernel in degree one. -/
def middleExp (p : L.Map (restrict (MonoidHom.id W) H.full)) :
    L.Map (restrict (MonoidHom.id W) H.cochain) where
  f₀ := p.f₀
  f₁ := (MonoidHom.fst S B).comp p.f₁
  eq₀ := p.eq₀
  eq₁ g a := congrArg Prod.fst (p.eq₁ g a)
  comm a := congrArg Prod.fst (p.comm a)
  regular _ _ := trivial

theorem middle_surjective (h : Function.Surjective p.f₁) : Function.Surjective (middleExp p).f₁ :=
  fun s => by
    obtain ⟨a,ha⟩ := h (s,1)
    exact ⟨a,congrArg Prod.fst ha⟩

/-- Logarithms of the auxiliary torus, stable under the action. Their
periods pair trivially with the original degree-zero geometric group. -/
structure AuxiliaryLogs where
  aux : Subgroup K
  lift : ∀ b : B, ∃ k ∈ aux, p.f₁ k = (1,b)
  stable : ∀ g k, k ∈ aux → L.act₁ g k ∈ aux
  orthogonal : ∀ a : p.f₁.ker, a.val ∈ aux → ∀ u, T.left a (u,1) = 1

namespace AuxiliaryLogs
variable {T} (Z : AuxiliaryLogs T)

theorem period (a : (middleExp p).f₁.ker) : ∃ b : p.f₁.ker, a.val / b.val ∈ Z.aux := by
  obtain ⟨k,hk,he⟩ := Z.lift (p.f₁ a.val).2
  have h : p.f₁ a.val = p.f₁ k := by
    rw [he]
    exact Prod.ext (MonoidHom.mem_ker.mp a.property) rfl
  exact ⟨⟨a.val / k,MonoidHom.mem_ker.mpr (by rw [map_div,h,div_self'])⟩,
    by change a.val / (a.val / k) ∈ Z.aux; rwa [div_div_cancel]⟩

def evaluate (a : (middleExp p).f₁.ker) : U →* M :=
  (T.left (Z.period a).choose).comp E.includeFull.f₀

theorem evaluate_eq (a : (middleExp p).f₁.ker) (b : p.f₁.ker) (h : a.val / b.val ∈ Z.aux)
    (u : U) : Z.evaluate a u = T.left b (u,1) := by
  have he : ((Z.period a).choose / b).val ∈ Z.aux := by
    have hh := Z.aux.div_mem h (Z.period a).choose_spec
    rwa [div_div_div_cancel_left] at hh
  have h₁ := Z.orthogonal _ he u
  rw [map_div,MonoidHom.div_apply,div_eq_one] at h₁
  exact h₁

def left : (middleExp p).f₁.ker →* U →* M where
  toFun := Z.evaluate
  map_one' := by
    apply MonoidHom.ext
    intro u
    rw [Z.evaluate_eq 1 1 (by rw [Subgroup.coe_one,Subgroup.coe_one,div_self']; exact Z.aux.one_mem),
      map_one]
    rfl
  map_mul' a b := by
    apply MonoidHom.ext
    intro u
    have he : (a * b).val / ((Z.period a).choose * (Z.period b).choose).val ∈ Z.aux := by
      rw [Subgroup.coe_mul,Subgroup.coe_mul,mul_div_mul_comm]
      exact Z.aux.mul_mem (Z.period a).choose_spec (Z.period b).choose_spec
    rw [Z.evaluate_eq _ _ he,map_mul,MonoidHom.mul_apply]
    rfl

/-- Restrict the geometric input to the point enlargement and descend
the period evaluation to the quotient logarithm calculation. -/
def cup : TorusLogCup (restrict π E.point) (middleExp p) M where
  left := Z.left
  right := T.right
  eq_left g a u := by
    have hh : (TorusLogarithm.act₁ (middleExp p) g a).val /
        (TorusLogarithm.act₁ p g (Z.period a).choose).val ∈ Z.aux := by
      have h := Z.stable g _ (Z.period a).choose_spec
      rw [map_div] at h
      exact h
    change Z.evaluate _ _ = g • Z.evaluate a u
    rw [Z.evaluate_eq _ _ hh]
    have h := T.eq_left g (Z.period a).choose ((pullMap π E.includeFull).f₀ u)
    rw [← (pullMap π E.includeFull).eq₀ g u] at h
    exact h
  eq_right := T.eq_right
  adj a u := by
    have h := Z.evaluate_eq (TorusLogarithm.d (middleExp p) a) (TorusLogarithm.d p a)
      (by change L.d a.val / L.d a.val ∈ Z.aux; rw [div_self']; exact Z.aux.one_mem) u
    exact h.trans (T.adj a (u,1))

def adjoint : TorusLogCup.Adjoint Z.cup T (pullMap π E.includeFull)
    (pullMap (MonoidHom.id W) H.dropPoint) where
  log := {
    f₀ := MonoidHom.id J, f₁ := MonoidHom.id K, eq₀ := fun _ _ => rfl,
    eq₁ := fun _ _ => rfl, comm := fun _ => rfl, regular := fun _ h => h }
  exp₀ _ := rfl
  exp₁ _ := rfl
  left a b h := Z.evaluate_eq a b (by change a.val = b.val at h; rw [h,div_self']; exact Z.aux.one_mem)
  right a b h := by
    have : a = b := Subtype.ext h
    subst b
    exact fun _ => rfl

end AuxiliaryLogs

section Arithmetic
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [MulDistribMulAction W (SeparableClosure F)ˣ]
  {q : W →* Gal(SeparableClosure F/F)} (d : IsWeilProjection q)
  (ha : ∀ (w : W) (m : (SeparableClosure F)ˣ), Units.map (q w).toMonoidHom m = w • m)
  {C₁ : TorusComplex Gal(SeparableClosure F/F) U V} {G : TorusEnlargement C₁ A}
  {T₁ : TorusLogCup (restrict q G.full) p (SeparableClosure F)ˣ}
  (Z : AuxiliaryLogs T₁) (h₀ : Function.Surjective p.f₀) (h₁ : Function.Surjective p.f₁)
  (P : G.point.Pairing H.cochain)

namespace AuxiliaryLogs

/-- The ordinary pairing on the intermediate complex has the specified
continuous Galois normalization on its extendible part. -/
def Normalized (r : LocalLogs q (restrict q G.point) (middleExp p) 1 1) : Prop :=
  ∀ x z, G.point.IsCycle x → H.cochain.IsCycle z →
    ExtendsLocally q (x.1 ∘ q) → ExtendsLocally q z.1 →
    P.pair x z = (r.pairing d.dense ha Z.cup h₀ (middle_surjective h₁) (localPhase F)).pair
      (pull q x) (pull (MonoidHom.id W) z)

theorem finiteNatural {r : LocalLogs q (restrict q G.point) (middleExp p) 1 1}
    (hn : Z.Normalized d ha h₀ h₁ P r) :
    G.FiniteNatural d ha H T₁ h₀ h₁ P := by
  intro x z hx hz l
  have h : ExtendsLocally q (x.1 ∘ q) := l.first.comp Prod.fst
  have k : ExtendsLocally q z.1 := l.second
  have hX : (extendible q (restrict q G.point)).IsCycle (pull q x) :=
    ⟨⟨trivial,h⟩,(cycle q hx).2⟩
  have hY : (extendible q (restrict (MonoidHom.id W) H.full)).IsCycle
      (pull (MonoidHom.id W) z) := ⟨⟨trivial,k⟩,(cycle (MonoidHom.id W) hz).2⟩
  have r' : LocalLogs q (restrict q G.full) p 1 1 :=
    ⟨l.first.comp (fun _ => 1),l.second.comp (fun _ => 1),l.geo₀,l.geo₁,l.dual₀,l.log₀,l.log₁⟩
  let g := pullMap q G.includeFull
  let f := pullMap (MonoidHom.id W) H.dropPoint
  have e := r.natural d.dense ha Z.cup h₀ (middle_surjective h₁) (localPhase F)
    T₁ h₀ h₁ r' g f Z.adjoint _ _ hX hY
  rw [hn x _ hx (H.dropPoint.cycle hz) h k]
  exact e.trans (r'.pair_eq d.dense ha T₁ h₀ h₁ (localPhase F)
    ((extendibleMap q g).cycle hX) hY)

end AuxiliaryLogs
end Arithmetic
end Langlands.Endoscopy.Weighted.TorusEnlargement
