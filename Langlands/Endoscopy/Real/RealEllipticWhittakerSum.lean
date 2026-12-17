import Langlands.Endoscopy.Real.RealEllipticExpansion

/-! # A common frame for the twisted splitting factor and the elliptic sums -/

noncomputable section

namespace Langlands.Endoscopy.Real

open EvenOrthogonal hiding matrix
open EllipticPlanes EllipticFiltration EllipticKilling EllipticTriple EllipticPosition
  EllipticVector EllipticSpin EllipticWord EllipticSplitting EllipticToral EllipticCone
  EllipticDescent EllipticSingular EllipticExponential EllipticAxes EllipticCorner EllipticFrame
  EllipticKernel EllipticKostant EllipticBigCell EllipticAlignment

namespace EllipticWhittakerSum

universe u

variable {m n : ℕ} [NeZero m] {G : Type u} [Group G] [MulAction G (algebra m)]
  {ρ : G →* Mat m} {ι : Point (X m) →* G} {φ : Wall m → SL →* G} {U V : Subgroup G}
  {S A : MulAut G} {τ B : algebra m → algebra m} {Y : algebra m} {k : Fin m → ℝ}

/-- The value of the splitting cocycle at complex conjugation for the ordered
    imaginary data, computed at the specified diagonalizer. -/
def value (ι : Point (X m) →* G) (φ : Wall m → SL →* G) (S : MulAut G)
    (g : G) (b : Word m n) : G :=
  transported ι S g (representative (φ ∘ b) (Fin.last n)) (correction exponent (fun _ => phase))

theorem change (l : Lemmas.{u,0}) (v : Data ρ ι φ U V matrix) (a : Actions ρ matrix U V S A τ B)
    (b : Word m n) (hl : remaining (act b (Fin.last n)) = ∅) (h : G) (t : Point (X m)) :
    value ι φ S (h * ι t) b = ι ((sigma t)⁻¹) * value ι φ S h b * ι t := by
  have he := EllipticDescent.transport v.pinning.toOnTorus b (Fin.last n) (quasi t⁻¹)
  rw [move_quasi l.word l.axes b hl, map_inv sigma t] at he
  let c : Point (X m) := correction exponent (fun _ => phase)
  have hc : ι c * ι ((sigma t)⁻¹) = ι ((sigma t)⁻¹) * ι c := by
    rw [← map_mul,mul_comm c _, map_mul]
  unfold value transported
  rw [map_mul S, mul_inv_rev, ← map_inv S, ← map_inv ι, quasi_action v.torus a.real,
    ← mul_assoc, mul_assoc (ι _), ← mul_assoc (representative _ _), he]
  simp only [← mul_assoc]
  rw [hc]

theorem same_class (l : Lemmas.{u,0}) (v : Data ρ ι φ U V matrix) (a : Actions ρ matrix U V S A τ B)
    (b : Word m n) (hl : remaining (act b (Fin.last n)) = ∅) {h g : G}
    (hh : A h = h) (hg : A g = g) (ht : h⁻¹ * g ∈ ι.range)
    {p : cycles (diagram m)} (hp : value ι φ S h b = ι p.val) :
    ∃! q : cycles (diagram m), value ι φ S g b = ι q.val ∧
      classOf (diagram m) q = classOf (diagram m) p := by
  obtain ⟨t,he⟩ := ht
  have hf : t ∈ fixed (diagram m) := by
    have e : ι (t.comp (diagram m).toMonoidHom) = ι t := by
      rw [← diagram_action v.torus a.diagram, he, map_mul, map_inv, hh, hg]
    intro x
    exact DFunLike.congr_fun (v.injective e) x
  let q := boundary (diagram m) ⟨t,hf⟩ * p
  have eq : value ι φ S g b = ι q.val := by
    rw [show g = h * ι t by rw [he,mul_inv_cancel_left], change l v a b hl, hp,
      ← map_mul, ← map_mul]
    apply congrArg ι
    change (sigma t)⁻¹ * p.val * t = (t / sigma t) * p.val
    rw [div_eq_mul_inv t (sigma t), mul_comm _ t, ← mul_assoc t]
  refine ⟨q,⟨eq,?_⟩,fun _ hq => Subtype.ext (v.injective (hq.1.symm.trans eq))⟩
  have hc : classOf (diagram m) (boundary (diagram m) ⟨t,hf⟩) = 1 :=
    (class_eq_one _ _).mpr ⟨t,hf,rfl⟩
  unfold q
  rw [map_mul, hc, one_mul]

/-- Triviality at a diagram-fixed witness implies triviality at the given frame. -/
theorem at_frame (l : Lemmas.{u,0}) (v : Data ρ ι φ U V matrix) (a : Actions ρ matrix U V S A τ B)
    (b : Word m n) (hl : remaining (act b (Fin.last n)) = ∅) {g : G} (hg : A g = g)
    (ha : StrictAnti k) (hk : ∀ i, 0 < k i) (hY : matrix Y = Matrix.diagonal (frequency k))
    (ht : Trivial ι φ S A Y g b) :
    ∃! q : cycles (diagram m), value ι φ S g b = ι q.val ∧ classOf (diagram m) q = 1 := by
  obtain ⟨h,hh,he,_,p,hp,hc⟩ := ht
  have hr : h⁻¹ * g ∈ ι.range := regular v.lie v.torus l.spin l.toral hY
    (fun _ _ => grade_eq_of_frequency ha hk) _ (by rw [mul_smul, ← he, inv_smul_smul])
  rw [← hc]
  exact same_class l v a b hl hh hg hr hp

open EllipticSum EllipticExpansion
open EllipticCohomology (includeCircle)
open _root_.Matrix (mulVec)

variable {s t r : PairSigns m} {d : ℝˣ} {R : ℂ} {e : Chart d s} {f : Chart d t}
  {E : ComplexChart e} {F : ComplexChart f} {δ : full m d} {u : CompactElliptic m}

/-- The Killing dual divided by the imaginary unit in paired coordinates. -/
def initial (k : Fin m → ℝ) : algebra m :=
  -Complex.I • (cartan fun i => (extend (scaled k) i : ℂ))

theorem scaled_order (ha : StrictAnti k) (hp : ∀ i, 0 < k i) :
    StrictAnti (scaled k) ∧ ∀ i, 0 < scaled k i :=
  ⟨fun _ _ h => div_lt_div_of_pos_right (ha h) four_pos, fun i => div_pos (hp i) four_pos⟩

/-- The same frame computes the transported Lie element, the differential in the
    real coadjoint orbit, and the splitting class. -/
def Based (ρ : G →* Mat m) (ι : Point (X m) →* G) (φ : Wall m → SL →* G)
    (S A : MulAut G) (R : ℂ) (E : ComplexChart e) (k : Fin m → ℝ)
    (D : Module.Dual ℂ (algebra m)) (g : G) (q : cycles (diagram m)) : Prop :=
  E.mirror = epsilon m (complexUnit d) ∧ frame R E = ρ g ∧ A g = g ∧
  (∃ h : G, S h = h ∧ ∀ T, differential R E k T = D (h • T)) ∧
  (∀ x, mulVec (matrix (g • initial k)) (mulVec (changeBasis m R) x) =
    mulVec (changeBasis m R) (EllipticTransport.parameter E (scaled k) x)) ∧
  (∃ (b : Word m (count m)) (p : Fin (count m) ≃ Upper m),
    (∀ j, act b j.castSucc (coroot (b j).val) = coroot (p j)) ∧
    remaining (act b (Fin.last _)) = ∅ ∧ value ι φ S g b = ι q.val) ∧
  classOf (diagram m) q = 1

theorem based (kill : RealEllipticKillingStatement) (l : Lemmas.{u,0})
    (v : Data ρ ι φ U V matrix) (a : Actions ρ matrix U V S A τ B)
    (ha : StrictAnti k) (hp : ∀ i, 0 < k i) {D : Module.Dual ℂ (algebra m)}
    (h : Aligned ρ ι φ S A d s R k D) :
    ∃ (e : Chart d s) (E : ComplexChart e) (g : G) (q : cycles (diagram m)),
      Based ρ ι φ S A R E k D g q := by
  obtain ⟨e,E,g,x,hm,hf,hg,hx,hd,b,p,he,hl,ht⟩ := h
  have hi : matrix (initial k) = Matrix.diagonal (frequency (scaled k)) :=
    (cartan_dual kill k).initial kill
  obtain ⟨ha',hp'⟩ := scaled_order ha hp
  obtain ⟨q,⟨hq,hc⟩,_⟩ := at_frame l v a b hl hg ha' hp' hi ht
  refine ⟨e,E,g,q,hm,hf,hg,⟨x,hx,hd⟩,?_,⟨b,p,he,hl,hq⟩,hc⟩
  apply EllipticTransport.in_split_basis E R
  rw [hf, ← v.lie.mul, hi]

/-- Include the inverse splitting factor for a character of the diagram-fixed torus
    cohomology. The embedding and the splitting data are common to every Weyl order. -/
def withSplitting (χ : H1 (diagram m) →* ℂˣ) (q : cycles (diagram m))
    (D : SignedOrder m → ℂ) (w : SignedOrder m) : ℂ :=
  ((χ (classOf (diagram m) q))⁻¹).val * D w

open EllipticSliced (tuple realSum relatedSum identity connectedCharacter)
open EllipticDiscriminant (Stable)
open EllipticPairing (Pairing)
open EllipticCompound (Dual Lifted compatible)
open EllipticCross (factor)

theorem with_factor {D : Module.Dual ℂ (algebra m)} {g : G} {q : cycles (diagram m)}
    (h : Based ρ ι φ S A R E k D g q) (χ : H1 (diagram m) →* ℂˣ)
    {P : Pairing m} {j : Dual (identity m) ≃* (Lifted (identity m) →ₜ* ℂˣ)}
    {c : EllipticSum.Section t} {c' : EllipticSum.Section r} {b : Half m → ℕ}
    {x : Stabilizer t → CompactElliptic m} {p : SignedOrder m → compatible (identity m)}
    (hs : Agreement P j (connectedCharacter r b) c c' b s x u p) :
    ∃ (h' : ∀ w, Preserves (p w).val.1) (L : ∀ w, Stable (tuple u w)),
      (∀ w, chamber (p w).val.1 (h' w) ≠ 0) ∧
      realSum c s r b x = weylSum P r b (fun w => (p w).val.1) h' ∧
      weylSum P r b (fun w => (p w).val.1) h' = relatedSum c'
        (withSplitting χ q fun w => factor j (connectedCharacter r b) r b (p w) (L w)) b u := by
  obtain ⟨_,_,_,_,_,_,hc⟩ := h
  obtain ⟨h',L,hn,_,_,hr,he⟩ := hs
  refine ⟨h',L,hn,hr,?_⟩
  unfold withSplitting
  simpa only [hc,map_one,inv_one,Units.val_one,one_mul] using he

/-- Algebraic and analytic inputs used to pass from the coadjoint limit to the sums. -/
structure Inputs : Prop where
  orient : RealEllipticFrameStatement
  align : RealEllipticAlignmentStatement
  corner : RealEllipticCornerStatement
  kill : RealEllipticKillingStatement
  sing : RealEllipticSingularStatement
  triple : RealEllipticTripleStatement
  cone : RealEllipticConeStatement
  exponential : RealEllipticExponentialStatement
  complexify : RealEllipticComplexificationStatement
  sums : EllipticExpansion.Hypotheses
  pairing : RealEllipticPairingStatement
  compound : RealEllipticCompoundStatement.{0}

/-- For integral weights, one source frame and one target chart serve for all
    dual signs, choices of sign representatives, and special transporters. -/
theorem of_cone (H : Inputs) (l : Lemmas.{u,0}) (v : Data ρ ι φ U V matrix)
    (a : Actions ρ matrix U V S A τ B) (hs : Covers ρ) {N : Subgroup G}
    (hn : N ≤ Subgroup.normalizer ι.range) (cover : OppositeCover U N V)
    {w : Fin m → ℕ} (ha : StrictAnti w) (hp : ∀ i, 0 < w i)
    (hr : R ^ 2 = d.val) (hreal : star R = if Even m then -R else R)
    (hl : InCone S (differential R E (fun i => (w i : ℝ))))
    (hδ : F.Realizes δ u) (hu : Function.Injective (eigenvalues (includeCircle m u))) :
    let k : Fin m → ℝ := fun i => w i
    let b := stableWeight w - torusRho m
    s = alternating m ∧
    ∃ (e' : Chart d s) (E' : ComplexChart e') (g : G) (q : cycles (diagram m))
      (f' : Chart d t) (F' : ComplexChart f'),
      Based ρ ι φ S A R E' k (differential R E k) g q ∧
      F'.Realizes δ u ∧ E'.transition F' ∈ special m (complexUnit d) ∧
      Nonempty (EllipticSum.Section t) ∧
      ∀ r : PairSigns m, Nonempty (EllipticSum.Section r) ∧
        b + EllipticCross.shift r = stableWeight w - EllipticCross.rho r ∧
        ∀ (c : EllipticSum.Section t) (c' : EllipticSum.Section r),
          Expansion E' F' (scaled k) δ u c c' b := by
  let k : Fin m → ℝ := fun i => w i
  have ha' : StrictAnti k := fun _ _ h => Nat.cast_lt.mpr (ha h)
  have hp' : ∀ i, 0 < k i := fun i => Nat.cast_pos.mpr (hp i)
  obtain ⟨hsgn,hal⟩ := EllipticAlignment.from_cone H.orient H.align H.corner H.kill H.sing H.triple
    H.cone H.exponential l v a hs hn cover ha' hp' hr hreal hl
  obtain ⟨e',E',g,q,hg⟩ := based H.kill l v a ha' hp' hal
  obtain ⟨f',F',ht,hδ'⟩ := EllipticTransport.special_target E' F H.complexify hδ
  obtain ⟨ha'',hp''⟩ := scaled_order ha' hp'
  refine ⟨hsgn,e',E',g,q,f',F',hg,hδ',ht,exists_section H.sums.sum t,fun r =>
    ⟨exists_section H.sums.sum r,EllipticCross.restored ha hp r,?_⟩⟩
  intro c c'
  exact expansion E' F' H.sums H.pairing H.compound c c' (stableWeight w - torusRho m) rfl
    ha'' hp'' ht hδ' hu

end EllipticWhittakerSum

end Langlands.Endoscopy.Real
