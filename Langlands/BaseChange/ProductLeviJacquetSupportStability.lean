import Langlands.BaseChange.ProductLeviInductionAutomorphism
import Langlands.BaseChange.ProductLeviSupportJacquetAutomorphism

/-! # Stability of the product-Levi Jacquet support filtration under entrywise transport -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2200000

namespace Langlands.PadicField.TopologicalData

open CategoryTheory
open GeneralLinear Geometric Induction BaseChange

universe u v z

variable {F : Type u} [Field F] [TopologicalSpace F]
  {p : ℕ} [Fact p.Prime] {D : PadicField.{v} p} [Algebra F D.Carrier]
  (T : D.TopologicalData) {n : ℕ} (B : BlockShape n) (Q S : BlockRefinement B)

local notation "E" => D.Carrier
local notation "H" => B.flatten Q
local notation "K" => B.flatten S

variable {a b : ℕ} (s : letI := T.topology
  OrderedDoubleCosets ((B.flatten Q).parabolic D.Carrier)
    ((B.flatten S).parabolic D.Carrier) (a + b))
  (hcut : letI := T.topology
    s.initialOrbits ⟨a, by omega⟩ = (coarseParabolicLocus (F := D) B Q)ᶜ)

local notation "U" => parabolicInductionSupportFiltration T H K s
local notation "J" => parabolicJacquetSupportFiltration T H K s
local notation "q" => productLeviQuotientMap T B Q S
set_option quotPrecheck false in
local notation "tail" => (J).quotientTail q (productLeviSupportCut_ker T B Q S s hcut)
  (productLeviQuotientMap_surjective T B Q S)
set_option quotPrecheck false in
local notation "I" => SmoothRep.pullbackFunctor (flattenedLeviEquivContinuous E B Q).symm ⋙
  T.normalizedRefinedInductionFunctor B Q

/-- The Jacquet map of the normalized inner intertwiner preserves each
step of the actual quotient tail of the ambient support filtration. -/
theorem productLeviJacquetSupport_mem_entrywise :
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ [IsModuleTopology F E] (σ : E ≃ₐ[F] E)
      (w : Fin (a + b) → Equiv.Perm (Fin n))
      (_hw : ∀ j, s.representative j = permutation n E (w j))
      (A : SmoothRep.{0, v, z} ℂ ((H).Levi E))
      (c : A.representation.Equiv (A.representation.comp (leviAut σ H).toMonoidHom))
      (e : ((I).obj A).representation.Equiv
        (((I).obj A).representation.comp (leviAut σ B).toMonoidHom)),
      (∀ (f : (I).obj A) (m : B.Levi E), eval _ _ (e f) (leviAut σ B m) = c (eval _ _ f m)) →
      ∀ (i : Fin (b + 1)) (x : RefinedJacquetModule B S ((I).obj A).representation),
        x ∈ ((tail).step i).obj A →
        refinedJacquetEntrywiseMap σ B S e.toIntertwiningMap x ∈ ((tail).step i).obj A := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  intro _ σ w hw A c e he i x hx
  let k := RepFunctorFiltration.tailIndex a b i
  let ρ := ((T.normalizedParabolicInductionFunctor H).obj A).representation
  let r := productLeviRestrictionMap T B Q A
  let d := T.parabolicInductionSigmaEquiv H σ A c
  obtain ⟨y, hy, hxy⟩ := ((J).step k).mem_directImage q A x |>.1 hx
  obtain ⟨f, hf, hyf⟩ := (K).mem_normalizedJacquetImage _ ρ ((U).step k |>.obj A) y |>.1 hy
  have hd := T.parabolicInductionSigmaEquiv_eval H σ A c f
  have hf' := T.parabolicInductionSupport_mem_entrywise H K s σ w hw k A A c.toLinearMap
    ⟨f, hf⟩ (d f) hd
  have hr : r (d f) = e (r f) := by
    apply Induction.smoothFunctions_ext
    intro m
    obtain ⟨m, rfl⟩ := (leviAut σ B).surjective m
    exact (T.productLeviRestrictionMap_eval_entrywise B Q σ A A c.toIntertwiningMap f (d f)
      hd m).trans (he (r f) m).symm
  have hx' : refinedJacquetMk B S ((I).obj A).representation (r f) = x :=
    (productLeviQuotientMap_mk T B Q S A f).symm.trans
      ((congrArg (((q).app A).hom) hyf).trans hxy)
  apply (((J).step k).mem_directImage q A _).2
  refine ⟨(K).jacquetMk ρ (d f), ⟨d f, hf', rfl⟩, ?_⟩
  exact (productLeviQuotientMap_mk T B Q S A (d f)).trans
    ((congrArg (refinedJacquetMk B S ((I).obj A).representation) hr).trans
      (congrArg (refinedJacquetEntrywiseMap σ B S e.toIntertwiningMap) hx'))

end Langlands.PadicField.TopologicalData
